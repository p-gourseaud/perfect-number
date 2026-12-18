# Prerequisites for `Formal Math / Lean 4 (LEMMA)` (`teamwork_lean`)

**Verdict:** `MISSING`  
**Workspace:** `/home/pg/projects/perfect-number`

Nothing was installed during this audit (probe-only mode).

## Missing Items

### 1. Missing LEMMA Run Inputs (must be provided by the user)

The request did not specify the required `Formal Math / Lean 4 (LEMMA)` run inputs:

- **Run folder (`folder`)**: Unspecified. Must be an absolute or `~/` path to a dedicated new or empty folder (or an earlier LEMMA run folder for the same `problem` and `root`), writable by the user. A project workspace or the problem file's folder does not count.
- **Problem file (`problem`)**: Unspecified. Must be an absolute or `~/` path to a readable `.lean` file (not `problem.lean` / `problem.orig.lean` inside the run folder).
- **Theorem name (`root`)**: Unspecified. Must be a plain identifier matching `[A-Za-z_][A-Za-z0-9_]*`, matching the theorem declared in `problem`.

*(Optional: `solution` folder, if specified, must be writable and disjoint from `folder`.)*

### 2. Missing `leap-tools` Binaries

The following required commands were not found on `PATH`:

- `leap`
- `state_manager_bin`
- `lean_verifier_tool_bin`
- `lean_search_tool_bin`

*(Note: `git`, GNU `timeout`, `uv`, and `python3` >= 3.10 with `pip` are already present on this machine.)*

#### Install Command

If `leap-cli` is installed, uninstall it first (it provides conflicting `leap` and tool names):

```bash
uv tool uninstall leap-cli; pipx uninstall leap-cli; python3 -m pip uninstall -y leap-cli; true
```

Then install the pinned `leap-tools` package using `uv` (the first working installer found on this machine):

```bash
uv tool install "git+https://github.com/billkunghappy/LEAP-CLI@f81ebec994884aba7dd78f903e403e3716b3787c#subdirectory=packaging/leap-tools"
```

#### Troubleshooting If Installation Fails

- Ensure GitHub and commit `f81ebec994884aba7dd78f903e403e3716b3787c` are reachable over the network and `git` is working.
- Ensure `uv`'s tool bin directory (`uv tool dir --bin`) is on `PATH` (run `uv tool update-shell` and open a new shell if `leap` is not found after install).
- If falling back to `pipx` or `pip`, ensure Python 3.10+ is used; note that `pip` may refuse on an `externally-managed-environment` (use `uv` instead), and `pipx ensurepath` or `python3 -m site --user-base` `bin/` must be on `PATH`.

### 3. Lean Verifier Backend (Not Yet Configured / Probed)

Because `leap` is not installed yet, the Lean verifier backend could not be probed via `leap doctor`. After installing `leap-tools`, ensure one of the following Lean backends is configured:

- **Default local Lean + Mathlib (`leap lean`)**: Installs Lean v4.34.0 and a matching Mathlib under `~/.leap/leap_lean` (~11 GB, ~10–20 minutes). Use `leap lean --yes --no-global` to leave the system's default Lean toolchain unchanged.
- **Existing Lake project (`leap lean --project DIR`)**: Reuses a Lake project on Mathlib v4.34.0 whose default targets build.
- **Remote verifier (`leap lean --kimina URL`)**: Uses a running `kimina-lean-server` while it answers, falling back to local Lean otherwise.
