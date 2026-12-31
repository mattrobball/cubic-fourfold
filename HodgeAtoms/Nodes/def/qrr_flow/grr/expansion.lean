module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- A linear map of a multiple of a main term and an alternating sum of corrections, term by
term. -/
theorem qrrFlowGRRMapExpansion {X Y ι κ : Type*} [Fintype ι] [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] (P : X →ₗ[ℚ] Y) (b : ℚ) (x : X) (y : Y) (hx : P x = y) (k : ℕ)
    (S : Finset κ) (u : ℕ → ι → κ → X) (v : ℕ → ι → κ → Y) (h : ∀ m i s, P (u m i s) = v m i s) :
    P (b • (x + ∑ m ∈ Finset.range k, (-1 : ℤ) ^ m • ∑ i, ∑ s ∈ S, u m i s)) =
      b • (y + ∑ m ∈ Finset.range k, (-1 : ℤ) ^ m • ∑ i, ∑ s ∈ S, v m i s) := by
  simp only [map_smul, map_add, map_sum, map_zsmul, hx, h]

end HodgeAtoms
