module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Basic.Real.Basic
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.formal_loop_module

@[expose] public noncomputable section

namespace HodgeAtoms.FormalLoop

universe u

variable {𝕜 : Type u} [CommRing 𝕜] {C : Type u} [AddCommGroup C] [Module 𝕜 C]
  (G : ℤ → Submodule 𝕜 C) (F : ℕ → Submodule 𝕜 C) (hF : Antitone F)
  {M : Type u} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type u} (degι : ι → ℤ) (level : ι → ℕ)


include hF in
/-- The joint filtration is descending. -/
theorem loopFiltration_antitone : Antitone (loopFiltration F energy level) := by
  intro a b h f hf m i hm hi
  exact hF h (hf m i (hm.trans_le (Nat.cast_le.2 h)) (hi.trans_le h))



end HodgeAtoms.FormalLoop
