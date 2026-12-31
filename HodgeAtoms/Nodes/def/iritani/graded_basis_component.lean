module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Analysis.Complex.Basic

public section

namespace HodgeAtoms

open scoped DirectSum

/-- In a graded vector space with a basis of homogeneous vectors, a vector with a nonzero
coordinate at a basis vector has a nonzero component in the degree of that basis vector. -/
theorem directSum_component_ne_zero_of_repr_ne_zero {V : ℕ → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] {K : Type} (b : Module.Basis K ℂ (⨁ i, V i)) (e : K → ℕ)
    (he : ∀ β q, q ≠ e β → (b β) q = 0) (x : ⨁ i, V i) (α : K) (h : b.repr x α ≠ 0) :
    x (e α) ≠ 0 := by
  classical
  let P : (⨁ i, V i) →ₗ[ℂ] (⨁ i, V i) :=
    (DirectSum.lof ℂ ℕ V (e α)).comp (DirectSum.component ℂ ℕ V (e α))
  have hP (y : ⨁ i, V i) : P y = DirectSum.of V (e α) (y (e α)) := rfl
  have hc : (b.coord α).comp P = b.coord α := by
    refine b.ext fun β => ?_
    show b.coord α (P (b β)) = b.coord α (b β)
    rw [hP]
    by_cases hβ : e β = e α
    · congr 1
      refine DFinsupp.ext fun q => ?_
      by_cases hq : q = e α
      · subst hq
        exact DirectSum.of_eq_same _ _
      · exact (DirectSum.of_eq_of_ne _ _ _ hq).trans (he β q (hβ ▸ hq)).symm
    · rw [he β (e α) (Ne.symm hβ), map_zero, map_zero, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      exact fun h => hβ (congrArg e h).symm
  intro h0
  refine h ?_
  have h1 := LinearMap.congr_fun hc x
  refine h1.symm.trans ?_
  show b.coord α (P x) = 0
  rw [hP, h0, map_zero, map_zero]

end HodgeAtoms
