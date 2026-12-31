module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import StacksFrontier.Homology.HomComplex.RHom

public section

open CategoryTheory CochainComplex.HomComplex

namespace HodgeAtoms

/-- A shifted composite represents the pre- and postcomposition of the original class. -/
theorem cechDeRham_total_sheafKappa_xt_eq_prePost {C : Type*} [Category C]
    [Preadditive C] {K K' L L' : CochainComplex C ℤ}
    (i : K' ⟶ K) (t : L ⟶ L') {d : ℤ} (z : Cocycle K L d) :
    CohomologyClass.mk (Cocycle.equivHomShift (n := d)
      (i ≫ Cocycle.equivHomShift.symm z ≫ (shiftFunctor (CochainComplex C ℤ) d).map t)) =
    Stacks.cohomologyClassPrecomp i L' d (Stacks.cohomologyClassPostcomp K t d (CohomologyClass.mk z)) := by
  have h : Cocycle.equivHomShift (n := d)
      (i ≫ Cocycle.equivHomShift.symm z ≫ (shiftFunctor (CochainComplex C ℤ) d).map t) =
      (z.postcomp t).precomp i := by
    apply (Cocycle.equivHomShift (n := d)).symm.injective
    rw [AddEquiv.symm_apply_apply, Cocycle.equivHomShift_symm_precomp,
      Cocycle.equivHomShift_symm_postcomp]
  rw [h, Stacks.cohomologyClassPostcomp_mk, Stacks.cohomologyClassPrecomp_mk]

end HodgeAtoms
