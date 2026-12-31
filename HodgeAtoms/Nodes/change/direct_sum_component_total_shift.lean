module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public section
namespace HodgeAtoms
/-- A homogeneous map on a graded direct sum computes each component degreewise. -/
@[blueprint "direct_sum_component_total_shift"]
theorem directSum_component_totalShift
    {R : Type*} [CommSemiring R] (M : ℤ → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (d m : ℤ) (f : ∀ i, M i →ₗ[R] M (i - d)) :
    (DirectSum.component R ℤ M (m - d)).comp
        (DirectSum.toModule R ℤ (DirectSum ℤ M)
          (fun i => (DirectSum.lof R ℤ M (i - d)).comp (f i))) =
      (f m).comp (DirectSum.component R ℤ M m) := by
  classical
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  by_cases h : i = m
  · subst i
    simp [LinearMap.comp_apply, DirectSum.toModule_lof]
  · have h' : i - d ≠ m - d := by omega
    simp [LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.component.of, h, h']
end HodgeAtoms
