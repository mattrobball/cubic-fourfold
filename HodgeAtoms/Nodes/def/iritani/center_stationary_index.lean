module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Basic
public section
namespace HodgeAtoms
/-- Indices before multiplying the five stationary expansions. The finitely
supported phase and logarithm multiplicities index exponential products. -/
@[blueprint "center_stationary_index"]
structure CenterStationaryIndex (r : ℕ) where
  inputPower : ℤ
  phase : ℕ →₀ ℕ
  logarithm : Fin r → (ℕ →₀ ℕ)
  binomial : Fin r → ℕ
  stirling : Option (Fin r) → ℕ
  inverse : Fin r → ℕ
  substitution : ℕ
  jacobian : ℕ
  divisor : ℕ
  moment : ℕ
end HodgeAtoms
