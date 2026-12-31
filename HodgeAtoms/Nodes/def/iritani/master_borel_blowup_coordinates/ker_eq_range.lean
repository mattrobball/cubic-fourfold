module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace HodgeAtoms

/-- Dimension count: if `r : V → A` is surjective, `j : B → V` is injective with
`r ∘ j = 0`, and `dim V ≤ dim A + dim B` over a field, then `ker r = range j`. -/
theorem ker_eq_range_of_surjective_injective_finrank_le {K V A B : Type}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (r : V →ₗ[K] A) (hr : Function.Surjective r)
    (j : B →ₗ[K] V) (hj : Function.Injective j)
    (h0 : ∀ b : B, r (j b) = 0)
    (hdim : Module.finrank K V ≤ Module.finrank K A + Module.finrank K B) :
    LinearMap.ker r = LinearMap.range j := by
  have hle : LinearMap.range j ≤ LinearMap.ker r := by
    intro v hv
    obtain ⟨b, hb⟩ := hv
    rw [LinearMap.mem_ker]
    rw [← hb]
    exact h0 b
  have hker : Module.finrank K (LinearMap.ker r) =
      Module.finrank K V - Module.finrank K A := by
    have h := LinearMap.finrank_range_add_finrank_ker r
    have hrange : Module.finrank K (LinearMap.range r) = Module.finrank K A := by
      rw [LinearMap.range_eq_top.mpr hr]
      exact finrank_top (R := K) (M := A)
    omega
  have hmono : Module.finrank K (LinearMap.range j) ≤
      Module.finrank K (LinearMap.ker r) := Submodule.finrank_mono hle
  have hfin : Module.finrank K (LinearMap.range j) = Module.finrank K (LinearMap.ker r) := by
    rw [LinearMap.finrank_range_of_inj hj, hker] at hmono ⊢
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

end HodgeAtoms
