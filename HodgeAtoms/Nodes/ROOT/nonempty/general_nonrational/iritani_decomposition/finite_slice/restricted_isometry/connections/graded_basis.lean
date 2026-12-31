module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.LinearAlgebra.Finsupp.VectorSpace

/-!
A basis of a graded space from bases of its degrees, read through isomorphisms of the degrees.
-/

public section

open scoped DirectSum

set_option autoImplicit false

namespace HodgeAtoms

/-- Bases of the degrees of a graded space, given after isomorphisms of the degrees, form a basis of
the whole space, with the coordinates read degree by degree. -/
theorem finiteSlice_graded_basis {ι : ℕ → Type} {M M' M'' : ℕ → Type}
    [∀ n, AddCommGroup (M n)] [∀ n, Module ℂ (M n)] [∀ n, AddCommGroup (M' n)]
    [∀ n, Module ℂ (M' n)] [∀ n, AddCommGroup (M'' n)] [∀ n, Module ℂ (M'' n)]
    (c : ∀ q, M q ≃ₗ[ℂ] M' q) (c' : ∀ q, M' q ≃ₗ[ℂ] M'' q)
    (b : ∀ q, Module.Basis (ι q) ℂ (M'' q)) :
    ∃ B : Module.Basis (Σ q, ι q) ℂ (⨁ q, M q),
      (∀ i, B i = DirectSum.of M i.1 ((c i.1).symm ((c' i.1).symm (b i.1 i.2)))) ∧
      ∀ (y : ⨁ q, M' q) (i : Σ q, ι q),
        B.repr ((DirectSum.congrLinearEquiv c).symm y) i = (b i.1).repr (c' i.1 (y i.1)) i.2 := by
  classical
  let B : Module.Basis (Σ q, ι q) ℂ (⨁ q, M q) :=
    DFinsupp.basis fun q => (b q).map ((c q).trans (c' q)).symm
  refine ⟨B, fun i => ?_, fun y i => ?_⟩
  · exact DFinsupp.basis_apply (fun q => (b q).map ((c q).trans (c' q)).symm) i
  · refine (DFinsupp.basis_repr (fun q => (b q).map ((c q).trans (c' q)).symm) _ i).trans ?_
    have h : ((DirectSum.congrLinearEquiv c).symm y) i.1 = (c i.1).symm (y i.1) := by
      rw [LinearEquiv.eq_symm_apply]
      have h' := congrArg (fun x : ⨁ q, M' q => x i.1)
        ((DirectSum.congrLinearEquiv c).apply_symm_apply y)
      refine Eq.trans ?_ h'
      rw [DirectSum.coe_congrLinearEquiv]
      exact (DirectSum.lmap_apply (fun n => (c n).toLinearMap) _ _).symm
    change (b i.1).repr (c' i.1 (c i.1 (((DirectSum.congrLinearEquiv c).symm y) i.1))) i.2 = _
    rw [h, LinearEquiv.apply_symm_apply]

end HodgeAtoms
