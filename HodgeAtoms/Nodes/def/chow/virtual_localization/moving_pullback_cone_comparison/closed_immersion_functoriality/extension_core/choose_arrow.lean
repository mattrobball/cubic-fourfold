module
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public section
open CategoryTheory DerivedCategory
namespace HodgeAtoms

/-- A derived morphism can be represented by a cochain map after choosing
isomorphic representatives for both endpoints. -/
theorem coneSpecialization_chooseArrow {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {L M : DerivedCategory B} (D : L ⟶ M) :
    ∃ (X Y : CochainComplex B ℤ) (d : X ⟶ Y) (η : Q.obj X ≅ L) (θ : Q.obj Y ≅ M),
      Q.map d ≫ θ.hom = η.hom ≫ D := by
  let F := (HomotopyCategory.quotient B (ComplexShape.up ℤ)).mapArrow ⋙ Qh.mapArrow
  let A := F.objPreimage (Arrow.mk D)
  let e : Q.mapArrow.obj A ≅ Arrow.mk D :=
    (Arrow.isoMk ((quotientCompQhIso B).symm.app A.left)
      ((quotientCompQhIso B).symm.app A.right)
      (quotientCompQhIso_inv_naturality A.hom).symm : Q.mapArrow.obj A ≅ F.obj A) ≪≫
        F.objObjPreimageIso (Arrow.mk D)
  exact ⟨A.left, A.right, A.hom, Arrow.leftFunc.mapIso e, Arrow.rightFunc.mapIso e, e.hom.w.symm⟩

end HodgeAtoms
