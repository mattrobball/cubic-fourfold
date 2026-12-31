module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Basic

/-!
The inverse of an isomorphism of graded spaces given degree by degree.
-/

public section

open scoped DirectSum

set_option autoImplicit false

namespace HodgeAtoms

variable {M M' : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module ℂ (M n)]
  [∀ n, AddCommGroup (M' n)] [∀ n, Module ℂ (M' n)] (c : ∀ q, M q ≃ₗ[ℂ] M' q)

/-- The inverse of a degreewise isomorphism, on the components. -/
theorem finiteSlice_graded_symm_apply (y : ⨁ q, M' q) (q : ℕ) :
    ((DirectSum.congrLinearEquiv c).symm y) q = (c q).symm (y q) := by
  rw [LinearEquiv.eq_symm_apply]
  have h := congrArg (fun x : ⨁ q, M' q => x q) ((DirectSum.congrLinearEquiv c).apply_symm_apply y)
  refine Eq.trans ?_ h
  rw [DirectSum.coe_congrLinearEquiv]
  exact (DirectSum.lmap_apply (fun n => (c n).toLinearMap) _ _).symm

/-- The inverse of a degreewise isomorphism is the map of the inverses. -/
theorem finiteSlice_graded_symm (y : ⨁ q, M' q) :
    (DirectSum.congrLinearEquiv c).symm y =
      DFinsupp.mapRange (fun q x => (c q).symm x) (fun _ => map_zero _) y := by
  refine DFinsupp.ext fun q => (finiteSlice_graded_symm_apply c y q).trans ?_
  exact (DFinsupp.mapRange_apply (fun q x => (c q).symm x) (fun _ => map_zero _) y q).symm

/-- The inverse of a degreewise isomorphism keeps homogeneous elements homogeneous. -/
theorem finiteSlice_graded_symm_of_ne (k : ℕ) (x : M' k) (n : ℕ) (hn : n ≠ k) :
    ((DirectSum.congrLinearEquiv c).symm (DirectSum.of M' k x)) n = 0 := by
  rw [finiteSlice_graded_symm_apply, DirectSum.of_eq_of_ne k n x hn, map_zero]

end HodgeAtoms
