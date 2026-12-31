module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace HodgeAtoms

/-- Let two additive operators on modules satisfy the same twisted Leibniz rule
`D (a • x) = δ a • x + σ a • D x`, and let a linear map carry a generating family to a family on which the
second operator has the same coefficients as the first one on the generating family. Then the linear map
commutes with the two operators. -/
theorem linearMap_commutes_of_frame {A M N ι : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Fintype ι] (Ψ : M →ₗ[A] N) (δ σ : A → A)
    (DM : M → M) (DN : N → N) (hDM : ∀ x y, DM (x + y) = DM x + DM y)
    (hDN : ∀ x y, DN (x + y) = DN x + DN y)
    (hM : ∀ a x, DM (a • x) = δ a • x + σ a • DM x) (hN : ∀ a x, DN (a • x) = δ a • x + σ a • DN x)
    (e : ι → M) (he : Submodule.span A (Set.range e) = ⊤) (c : ι → ι → A)
    (hcM : ∀ i, DM (e i) = ∑ j, c i j • e j) (hcN : ∀ i, DN (Ψ (e i)) = ∑ j, c i j • Ψ (e j)) (x : M) :
    Ψ (DM x) = DN (Ψ x) := by
  have hM0 : DM 0 = 0 := by
    have h := hDM 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hN0 : DN 0 = 0 := by
    have h := hDN 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hx : x ∈ Submodule.span A (Set.range e) := by
    rw [he]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hcM, hcN, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul Ψ _ _
  | zero => rw [hM0, map_zero, hN0]
  | add x y _ _ hx hy => rw [hDM, map_add, hx, hy, map_add, hDN]
  | smul a x _ hx => rw [hM, map_add, map_smul, map_smul, hx, map_smul, hN]

end HodgeAtoms
