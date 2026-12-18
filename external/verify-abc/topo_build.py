#!/usr/bin/env python3
"""Compile a subset of `OAI.*` modules in RAM-safe topological batches.

Lake spawns up to `hardware_concurrency()` concurrent `lean` processes, which
can OOM machines with many CPU cores and moderate RAM (e.g. 32 cores / 19 GiB).
This helper computes the exact transitive `OAI.*` import DAG for the requested
root modules and invokes `lake build` in topological batches of at most
`--batch-size` ready modules, strictly bounding concurrent `lean` processes.
"""

import argparse
from collections import deque
import os
from pathlib import Path
import re
import subprocess
import sys
import time

IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)"
)


def compute_dag(lean_src_root: Path, seeds: list[str]) -> dict[str, list[str]]:
    deps: dict[str, list[str]] = {}
    queue: deque[str] = deque(seeds)
    while queue:
        mod = queue.popleft()
        if mod in deps:
            continue
        src = lean_src_root / (mod.replace(".", "/") + ".lean")
        if not src.is_file():
            raise FileNotFoundError(
                f"Module source missing: {src}\n"
                "Run scripts/verify_external_proofs.sh to populate sparse-checkout."
            )
        oai_deps: list[str] = []
        with src.open(encoding="utf-8") as fh:
            for line in fh:
                match = IMPORT_RE.match(line)
                if match and match.group(1).startswith("OAI."):
                    dep = match.group(1)
                    oai_deps.append(dep)
                    if dep not in deps:
                        queue.append(dep)
        deps[mod] = list(dict.fromkeys(oai_deps))
    return deps


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-src",
        type=Path,
        required=True,
        help="Path to external/openai-math/lean",
    )
    parser.add_argument(
        "--build-dir",
        type=Path,
        required=True,
        help="Path to Lake workspace (external/verify-abc)",
    )
    parser.add_argument(
        "--batch-size",
        type=int,
        default=4,
        help="Maximum concurrent OAI modules built per Lake invocation (default: 4)",
    )
    parser.add_argument(
        "targets",
        nargs="+",
        help="Root OAI module names to compile",
    )
    args = parser.parse_args()

    if args.batch_size < 1:
        parser.error("--batch-size must be >= 1")

    deps = compute_dag(args.lean_src, args.targets)
    indeg = {m: len(ds) for m, ds in deps.items()}
    rdeps: dict[str, list[str]] = {m: [] for m in deps}
    for m, ds in deps.items():
        for d in ds:
            rdeps[d].append(m)

    build_lib = args.build_dir / ".lake" / "build" / "lib" / "lean"

    def is_built(mod: str) -> bool:
        return (build_lib / (mod.replace(".", "/") + ".olean")).is_file()

    done: set[str] = set()
    ready = sorted(m for m, deg in indeg.items() if deg == 0)
    total = len(deps)

    while True:
        already = [m for m in ready if is_built(m)]
        if not already:
            break
        for m in already:
            ready.remove(m)
            done.add(m)
            for u in rdeps[m]:
                indeg[u] -= 1
                if indeg[u] == 0:
                    ready.append(u)
        ready.sort()

    print(
        f"[topo_build] targets={args.targets} total={total} "
        f"already_built={len(done)} remaining={total - len(done)} "
        f"batch_size={args.batch_size}",
        flush=True,
    )

    t_start = time.time()
    batch_idx = 0
    while ready:
        batch = ready[: args.batch_size]
        ready = ready[args.batch_size :]
        batch_idx += 1
        tb = time.time()
        res = subprocess.run(
            ["lake", "build", "-q", *batch],
            cwd=args.build_dir,
            text=True,
        )
        dt = time.time() - tb
        if res.returncode != 0:
            print(
                f"[topo_build] FAILED at batch {batch_idx} ({batch}): rc={res.returncode}",
                file=sys.stderr,
                flush=True,
            )
            return res.returncode
        for m in batch:
            done.add(m)
            for u in rdeps[m]:
                indeg[u] -= 1
                if indeg[u] == 0:
                    ready.append(u)
        ready.sort()
        elapsed = time.time() - t_start
        if batch_idx % 5 == 0 or not ready:
            print(
                f"[topo_build] batch {batch_idx:3d}: {len(done)}/{total} "
                f"({100.0 * len(done) / total:.1f}%) last={dt:.1f}s elapsed={elapsed:.0f}s",
                flush=True,
            )

    print(f"[topo_build] Final top-level lake build check: {args.targets}", flush=True)
    final = subprocess.run(["lake", "build", *args.targets], cwd=args.build_dir)
    return final.returncode


if __name__ == "__main__":
    sys.exit(main())
