module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.NatIso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory

universe u

/-- The composite comparison map of a presentation map built from a composite
and a transport of presentation maps equals the composite of the source model
with the descended comparison, given the component equations of the
constituent source-model isomorphisms. -/
@[blueprint "HodgeAtoms.Stack.dmCotangentPaste_heL"]
theorem dmCotangentPaste_heL {C1 C2 : Type*} [Category C1] [Category C2]
    (F : C1 ⥤ C2) (G : C2 ⥤ C2) (iId : G ≅ 𝟭 C2)
    {oPu oC oCbar : C1} {oPcL1 oPvPu oRvPcL1 oPcL oBbar oB oBstar : C2}
    {pu2 : oPu ⟶ oCbar} {rQu : oC ⟶ oCbar} {rQuInv : oCbar ⟶ oC}
    {k2 : oPu ⟶ oC} {pvCot : F.obj oCbar ⟶ oBbar} {rvCot : G.obj oBbar ⟶ oBstar}
    {descentVal : F.obj oC ⟶ oB} {ρB : oB ⟶ oBstar} {ρv : oBbar ⟶ oBstar}
    {pcL1_2 : oPcL1 ⟶ oBbar} {pvPu2 : oPvPu ⟶ oBbar}
    {rvPcL1_2 : oRvPcL1 ⟶ oBstar} {pcL2 : oPcL ⟶ oBstar}
    (isoA1 : F.obj oPu ≅ oPvPu) (isoT1 : oPvPu ≅ oPcL1)
    (isoA2 : G.obj oPcL1 ≅ oRvPcL1) (isoBL : oRvPcL1 ≅ oPcL)
    (hisoA1 : isoA1.hom ≫ pvPu2 = F.map pu2 ≫ pvCot)
    (hisoT1 : isoT1.hom ≫ pcL1_2 = pvPu2)
    (hisoA2 : isoA2.hom ≫ rvPcL1_2 = G.map pcL1_2 ≫ rvCot)
    (hisoBL : isoBL.hom ≫ pcL2 = rvPcL1_2)
    (hk2eq : F.map k2 = F.map pu2 ≫ F.map rQuInv)
    (hrInv : rQuInv ≫ rQu = 𝟙 oCbar)
    (hH1eq : descentVal ≫ ρB = F.map rQu ≫ pvCot ≫ ρv)
    (hρv : ρv = iId.inv.app oBbar ≫ rvCot) :
    (isoA1 ≪≫ isoT1 ≪≫ (⟨iId.inv.app oPcL1, iId.hom.app oPcL1, iId.inv_hom_id_app oPcL1, iId.hom_inv_id_app oPcL1⟩ : oPcL1 ≅ G.obj oPcL1) ≪≫ isoA2 ≪≫ isoBL).hom ≫ pcL2 =
      ((F.map k2 ≫ descentVal) ≫ ρB) := by
  have hnat1 : iId.inv.app oPcL1 ≫ G.map pcL1_2 = pcL1_2 ≫ iId.inv.app oBbar := by
    have h := iId.inv.naturality pcL1_2
    simp only [Functor.id_map] at h
    exact h.symm
  have hstep : (isoA1 ≪≫ isoT1 ≪≫ (⟨iId.inv.app oPcL1, iId.hom.app oPcL1, iId.inv_hom_id_app oPcL1, iId.hom_inv_id_app oPcL1⟩ : oPcL1 ≅ G.obj oPcL1) ≪≫ isoA2 ≪≫ isoBL).hom ≫ pcL2 =
      F.map pu2 ≫ pvCot ≫ ρv := by
    have u0 : (isoA1 ≪≫ isoT1 ≪≫ (⟨iId.inv.app oPcL1, iId.hom.app oPcL1, iId.inv_hom_id_app oPcL1, iId.hom_inv_id_app oPcL1⟩ : oPcL1 ≅ G.obj oPcL1) ≪≫ isoA2 ≪≫ isoBL).hom ≫ pcL2 =
        ((((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ isoA2.hom) ≫ isoBL.hom) ≫ pcL2 := by
      simp only [Iso.trans_hom, Category.assoc]
    have u1 : ((((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ isoA2.hom) ≫ isoBL.hom) ≫ pcL2 =
        (((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ isoA2.hom) ≫ (isoBL.hom ≫ pcL2) :=
      Category.assoc _ _ _
    have u2 : (((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ isoA2.hom) ≫ (isoBL.hom ≫ pcL2) =
        (((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ isoA2.hom) ≫ rvPcL1_2 :=
      congrArg (fun z => (((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ isoA2.hom) ≫ z) hisoBL
    have u3 : (((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ isoA2.hom) ≫ rvPcL1_2 =
        ((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ (isoA2.hom ≫ rvPcL1_2) :=
      Category.assoc _ _ _
    have u4 : ((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ (isoA2.hom ≫ rvPcL1_2) =
        ((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ (G.map pcL1_2 ≫ rvCot) :=
      congrArg (fun z => ((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ z) hisoA2
    have u5 : ((isoA1.hom ≫ isoT1.hom) ≫ iId.inv.app oPcL1) ≫ (G.map pcL1_2 ≫ rvCot) =
        (isoA1.hom ≫ isoT1.hom) ≫ (iId.inv.app oPcL1 ≫ (G.map pcL1_2 ≫ rvCot)) :=
      Category.assoc _ _ _
    have u6 : (isoA1.hom ≫ isoT1.hom) ≫ (iId.inv.app oPcL1 ≫ (G.map pcL1_2 ≫ rvCot)) =
        (isoA1.hom ≫ isoT1.hom) ≫ ((iId.inv.app oPcL1 ≫ G.map pcL1_2) ≫ rvCot) :=
      congrArg (fun z => (isoA1.hom ≫ isoT1.hom) ≫ z) (Category.assoc _ _ _).symm
    have u7 : (isoA1.hom ≫ isoT1.hom) ≫ ((iId.inv.app oPcL1 ≫ G.map pcL1_2) ≫ rvCot) =
        (isoA1.hom ≫ isoT1.hom) ≫ ((pcL1_2 ≫ iId.inv.app oBbar) ≫ rvCot) :=
      congrArg (fun z => (isoA1.hom ≫ isoT1.hom) ≫ (z ≫ rvCot)) hnat1
    have u8 : (isoA1.hom ≫ isoT1.hom) ≫ ((pcL1_2 ≫ iId.inv.app oBbar) ≫ rvCot) =
        (isoA1.hom ≫ isoT1.hom) ≫ (pcL1_2 ≫ (iId.inv.app oBbar ≫ rvCot)) :=
      congrArg (fun z => (isoA1.hom ≫ isoT1.hom) ≫ z) (Category.assoc _ _ _)
    have u9 : (isoA1.hom ≫ isoT1.hom) ≫ (pcL1_2 ≫ (iId.inv.app oBbar ≫ rvCot)) =
        isoA1.hom ≫ ((isoT1.hom ≫ pcL1_2) ≫ (iId.inv.app oBbar ≫ rvCot)) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun z => isoA1.hom ≫ z) (Category.assoc _ _ _).symm)
    have u10 : isoA1.hom ≫ ((isoT1.hom ≫ pcL1_2) ≫ (iId.inv.app oBbar ≫ rvCot)) =
        isoA1.hom ≫ (pvPu2 ≫ (iId.inv.app oBbar ≫ rvCot)) :=
      congrArg (fun z => isoA1.hom ≫ (z ≫ (iId.inv.app oBbar ≫ rvCot))) hisoT1
    have u11 : isoA1.hom ≫ (pvPu2 ≫ (iId.inv.app oBbar ≫ rvCot)) =
        (isoA1.hom ≫ pvPu2) ≫ (iId.inv.app oBbar ≫ rvCot) :=
      (Category.assoc _ _ _).symm
    have u12 : (isoA1.hom ≫ pvPu2) ≫ (iId.inv.app oBbar ≫ rvCot) =
        (F.map pu2 ≫ pvCot) ≫ (iId.inv.app oBbar ≫ rvCot) :=
      congrArg (fun z => z ≫ (iId.inv.app oBbar ≫ rvCot)) hisoA1
    have u13 : (F.map pu2 ≫ pvCot) ≫ (iId.inv.app oBbar ≫ rvCot) =
        F.map pu2 ≫ pvCot ≫ (iId.inv.app oBbar ≫ rvCot) :=
      Category.assoc _ _ _
    have u14 : F.map pu2 ≫ pvCot ≫ (iId.inv.app oBbar ≫ rvCot) =
        F.map pu2 ≫ pvCot ≫ ρv :=
      congrArg (fun z => F.map pu2 ≫ pvCot ≫ z) hρv.symm
    exact u0.trans (u1.trans (u2.trans (u3.trans (u4.trans (u5.trans (u6.trans (u7.trans (u8.trans (u9.trans (u10.trans (u11.trans (u12.trans (u13.trans u14)))))))))))))
  have hRHS2 : ((F.map k2 ≫ descentVal) ≫ ρB) = F.map pu2 ≫ pvCot ≫ ρv := by
    have s1 : ((F.map k2 ≫ descentVal) ≫ ρB) =
        (((F.map pu2 ≫ F.map rQuInv) ≫ descentVal) ≫ ρB) :=
      congrArg (· ≫ ρB) (congrArg (· ≫ descentVal) hk2eq)
    have s2 : (((F.map pu2 ≫ F.map rQuInv) ≫ descentVal) ≫ ρB) =
        (F.map pu2 ≫ F.map rQuInv) ≫ (descentVal ≫ ρB) := Category.assoc _ _ _
    have s3 : (F.map pu2 ≫ F.map rQuInv) ≫ (descentVal ≫ ρB) =
        F.map pu2 ≫ (F.map rQuInv ≫ (descentVal ≫ ρB)) := Category.assoc _ _ _
    have s4 : F.map pu2 ≫ (F.map rQuInv ≫ (descentVal ≫ ρB)) =
        F.map pu2 ≫ (F.map rQuInv ≫ (F.map rQu ≫ (pvCot ≫ ρv))) :=
      congrArg (fun z => F.map pu2 ≫ (F.map rQuInv ≫ z)) hH1eq
    have s5 : F.map pu2 ≫ (F.map rQuInv ≫ (F.map rQu ≫ (pvCot ≫ ρv))) =
        F.map pu2 ≫ ((F.map rQuInv ≫ F.map rQu) ≫ (pvCot ≫ ρv)) :=
      congrArg (fun z => F.map pu2 ≫ z) (Category.assoc _ _ _).symm
    have s6 : F.map pu2 ≫ ((F.map rQuInv ≫ F.map rQu) ≫ (pvCot ≫ ρv)) =
        F.map pu2 ≫ (F.map (rQuInv ≫ rQu) ≫ (pvCot ≫ ρv)) :=
      congrArg (fun z => F.map pu2 ≫ (z ≫ (pvCot ≫ ρv)))
        (Functor.map_comp F rQuInv rQu).symm
    have s7 : F.map pu2 ≫ (F.map (rQuInv ≫ rQu) ≫ (pvCot ≫ ρv)) =
        F.map pu2 ≫ (F.map (𝟙 oCbar) ≫ (pvCot ≫ ρv)) :=
      congrArg (fun z => F.map pu2 ≫ (z ≫ (pvCot ≫ ρv)))
        (congrArg F.map hrInv)
    have s8 : F.map pu2 ≫ (F.map (𝟙 oCbar) ≫ (pvCot ≫ ρv)) =
        F.map pu2 ≫ (pvCot ≫ ρv) :=
      (congrArg (fun z => F.map pu2 ≫ (z ≫ (pvCot ≫ ρv)))
        (CategoryTheory.Functor.map_id F oCbar)).trans
        (congrArg (fun z => F.map pu2 ≫ z) (Category.id_comp _))
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
  exact hstep.trans hRHS2.symm

end HodgeAtoms.Stack
