module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory

universe u

/-- The final assembly of the base-change pasting identity from the two
component comparison equations and the uniqueness isomorphism between the
two composite presentation maps. -/
@[blueprint "HodgeAtoms.Stack.dmCotangentPaste_final"]
theorem dmCotangentPaste_final {C : Type*} [Category C]
    {oSrc oSrcR oC oC0 oB oBstar oPcL oPcR oMidR oEt oTr oQt : C}
    {mL : oSrc ⟶ oC} {dL : oC ⟶ oB}
    {mR : oSrcR ⟶ oC0} {invId : oC0 ⟶ oMidR} {dR : oMidR ⟶ oB}
    {invρ : oBstar ⟶ oB}
    {pcL2 : oPcL ⟶ oBstar} {pcR2 : oPcR ⟶ oBstar}
    {s : oB ⟶ oEt} {t : oEt ⟶ oTr} {qq : oTr ⟶ oQt}
    (eL : oSrc ≅ oPcL) (χ : oPcL ≅ oPcR) (eR : oSrcR ≅ oPcR)
    (heL' : (mL ≫ dL) = eL.hom ≫ pcL2 ≫ invρ)
    (heR' : ((mR ≫ invId) ≫ dR) = (eR.hom ≫ pcR2) ≫ invρ)
    (hχ : χ.hom ≫ pcR2 = pcL2) :
    mL ≫ dL ≫ s ≫ t ≫ qq =
      (eL ≪≫ χ ≪≫ eR.symm).hom ≫ mR ≫ invId ≫ dR ≫ s ≫ t ≫ qq := by
  have F1 : mL ≫ dL ≫ s ≫ t ≫ qq =
      ((eL.hom ≫ pcL2 ≫ invρ) ≫ s ≫ t ≫ qq) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s ≫ t ≫ qq) heL')
  have F2 : ((eL.hom ≫ pcL2 ≫ invρ) ≫ s ≫ t ≫ qq) =
      eL.hom ≫ χ.hom ≫ pcR2 ≫ invρ ≫ s ≫ t ≫ qq :=
    (congrArg (· ≫ s ≫ t ≫ qq) (congrArg (fun z => eL.hom ≫ z ≫ invρ) hχ.symm)).trans
      ((Category.assoc eL.hom ((χ.hom ≫ pcR2) ≫ invρ) (s ≫ t ≫ qq)).trans
        ((congrArg (eL.hom ≫ ·) (Category.assoc (χ.hom ≫ pcR2) invρ (s ≫ t ≫ qq))).trans
          (congrArg (eL.hom ≫ ·) (Category.assoc χ.hom pcR2 (invρ ≫ s ≫ t ≫ qq)))))
  have F3 : eL.hom ≫ χ.hom ≫ pcR2 ≫ invρ ≫ s ≫ t ≫ qq =
      eL.hom ≫ χ.hom ≫ eR.inv ≫ eR.hom ≫ pcR2 ≫ invρ ≫ s ≫ t ≫ qq := by
    have h := congrArg (fun z => eL.hom ≫ χ.hom ≫ z ≫ pcR2 ≫ invρ ≫ s ≫ t ≫ qq)
      (Iso.inv_hom_id eR).symm
    simp only [Category.assoc, Category.id_comp] at h
    exact h
  have F4 : eL.hom ≫ χ.hom ≫ eR.inv ≫ eR.hom ≫ pcR2 ≫ invρ ≫ s ≫ t ≫ qq =
      (eL ≪≫ χ ≪≫ eR.symm).hom ≫ mR ≫ invId ≫ dR ≫ s ≫ t ≫ qq := by
    have h1 : eL.hom ≫ χ.hom ≫ eR.inv ≫ eR.hom ≫ pcR2 ≫ invρ ≫ s ≫ t ≫ qq =
        ((eL.hom ≫ χ.hom) ≫ eR.inv) ≫ (((eR.hom ≫ pcR2) ≫ invρ) ≫ s ≫ t ≫ qq) := by
      simp only [Category.assoc]
    have h2 : ((eL.hom ≫ χ.hom) ≫ eR.inv) ≫ (((eR.hom ≫ pcR2) ≫ invρ) ≫ s ≫ t ≫ qq) =
        ((eL.hom ≫ χ.hom) ≫ eR.inv) ≫ (((mR ≫ invId) ≫ dR) ≫ s ≫ t ≫ qq) :=
      congrArg (fun z => ((eL.hom ≫ χ.hom) ≫ eR.inv) ≫ z) (congrArg (· ≫ s ≫ t ≫ qq) heR'.symm)
    have h4 : ((eL.hom ≫ χ.hom) ≫ eR.inv) ≫ (((mR ≫ invId) ≫ dR) ≫ s ≫ t ≫ qq) =
        (eL ≪≫ χ ≪≫ eR.symm).hom ≫ mR ≫ invId ≫ dR ≫ s ≫ t ≫ qq := by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    exact h1.trans (h2.trans h4)
  exact F1.trans (F2.trans (F3.trans F4))

end HodgeAtoms.Stack
