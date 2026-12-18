module

public import Strategy.Proofs.PadicLog.Def
public import Strategy.Proofs.PadicLog.Series
public import Strategy.Proofs.PadicLog.Approximation
public import Strategy.Proofs.PadicLog.Basic
public import Strategy.Proofs.PadicLog.Disc
public import Strategy.Proofs.PadicLog.Exp

/-!
# Bibliothèque autonome de logarithmes $p$-adiques (`Padic.log`, `PadicComplex.log`, `expRadius`)

Point d'entrée unique ré-exportant les 6 modules portés en Lean `v4.37.0` + Mathlib `v4.37.0`
depuis `OAI/NumberTheory/Transcendence/PadicLogarithms/Log/` (`openai/math`,
commit `d8a83e95f2784780115951f4e26343f0de305676`, sous licence **Apache License 2.0**).

Zéro `sorry`, zéro `axiom`, zéro `native_decide`, zéro `instance` globale conflictuelle (`IMP-06`).
-/
