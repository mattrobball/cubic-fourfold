module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
Coordinates of a graded vector in a homogeneous basis.
-/

public section

open scoped DirectSum

set_option autoImplicit false

namespace HodgeAtoms

/-- A coordinate in a homogeneous basis only sees the component of the degree of that basis
element. -/
theorem finiteSlice_repr_eq_zero_of_component {ι : Type} {M : ℕ → Type} [∀ n, AddCommGroup (M n)]
    [∀ n, Module ℂ (M n)] (b : Module.Basis ι ℂ (⨁ n, M n)) (deg : ι → ℕ)
    (hb : ∀ i n, n ≠ deg i → (b i) n = 0) (y : ⨁ n, M n) (i : ι) (hy : y (deg i) = 0) :
    b.repr y i = 0 := by
  classical
  have h : (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) ∘ₗ
      (DirectSum.lof ℂ ℕ M (deg i) ∘ₗ DirectSum.component ℂ ℕ M (deg i)) =
      Finsupp.lapply i ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun j => ?_
    by_cases hj : deg j = deg i
    · have h1 : DirectSum.lof ℂ ℕ M (deg i) ((b j) (deg i)) = b j := by
        refine DFinsupp.ext fun n => ?_
        by_cases hn : n = deg i
        · subst hn
          exact DirectSum.of_eq_same (deg i) ((b j) (deg i))
        · refine (DirectSum.of_eq_of_ne (deg i) n ((b j) (deg i)) hn).trans ?_
          exact (hb j n (by rwa [hj])).symm
      exact congrArg (fun x => b.repr x i) h1
    · have h1 : (b j) (deg i) = 0 := hb j (deg i) fun h => hj h.symm
      have h2 : b.repr (b j) i = 0 := by
        rw [b.repr_self]
        exact Finsupp.single_eq_of_ne fun h => hj (by rw [h])
      refine Eq.trans ?_ h2.symm
      change b.repr (DirectSum.lof ℂ ℕ M (deg i) ((b j) (deg i))) i = 0
      rw [h1, map_zero, map_zero, Finsupp.zero_apply]
  have h3 := LinearMap.congr_fun h y
  refine h3.symm.trans ?_
  change b.repr (DirectSum.lof ℂ ℕ M (deg i) (y (deg i))) i = 0
  rw [hy, map_zero, map_zero, Finsupp.zero_apply]

end HodgeAtoms
