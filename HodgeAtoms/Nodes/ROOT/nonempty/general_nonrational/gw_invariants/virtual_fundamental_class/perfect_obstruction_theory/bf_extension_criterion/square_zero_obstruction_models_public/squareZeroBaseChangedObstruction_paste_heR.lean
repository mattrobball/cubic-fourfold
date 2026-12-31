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
and a transport of presentation maps on the test side equals the composite of
the source model with the descended comparison there, given the component
equations of the constituent source-model isomorphisms. -/
@[blueprint "HodgeAtoms.Stack.dmCotangentPaste_heR"]
theorem dmCotangentPaste_heR {C : Type*} [Category C]
    (G : C ⥤ C) (iId : G ≅ 𝟭 C)
    {oP0 oCbar0 oC0 oB oBstar oBbarW2 oPwP0 oPcR1 oRwPcR1 oPcR : C}
    {p0_2 : oP0 ⟶ oCbar0} {rQ0inv : oCbar0 ⟶ oC0} {rQ0 : oC0 ⟶ oCbar0}
    {ofSq0_2 : oP0 ⟶ oC0}
    {descentR : G.obj oC0 ⟶ oB} {ρBR : oB ⟶ oBstar} {ρw : oBbarW2 ⟶ oBstar}
    {cotW : G.obj oCbar0 ⟶ oBbarW2} {cotRw : G.obj oBbarW2 ⟶ oBstar}
    {pcR1_2 : oPcR1 ⟶ oBbarW2} {pwP0_2 : oPwP0 ⟶ oBbarW2}
    {rwPcR1_2 : oRwPcR1 ⟶ oBstar} {pcR2 : oPcR ⟶ oBstar}
    (isoC1 : G.obj oP0 ≅ oPwP0) (isoT1R : oPwP0 ≅ oPcR1)
    (isoC2 : G.obj oPcR1 ≅ oRwPcR1) (isoBR : oRwPcR1 ≅ oPcR)
    (hisoC1 : isoC1.hom ≫ pwP0_2 = G.map p0_2 ≫ cotW)
    (hisoT1R : isoT1R.hom ≫ pcR1_2 = pwP0_2)
    (hisoC2 : isoC2.hom ≫ rwPcR1_2 = G.map pcR1_2 ≫ cotRw)
    (hisoBR : isoBR.hom ≫ pcR2 = rwPcR1_2)
    (hk02eq : ofSq0_2 ≫ iId.inv.app oC0 = (p0_2 ≫ rQ0inv) ≫ iId.inv.app oC0)
    (hrInv : rQ0inv ≫ rQ0 = 𝟙 oCbar0)
    (hH2eq : descentR ≫ ρBR = G.map rQ0 ≫ cotW ≫ ρw)
    (hρw : ρw = iId.inv.app oBbarW2 ≫ cotRw) :
    ((⟨iId.inv.app oP0, iId.hom.app oP0, iId.inv_hom_id_app oP0,
        iId.hom_inv_id_app oP0⟩ : oP0 ≅ G.obj oP0) ≪≫ isoC1 ≪≫ isoT1R ≪≫
      (⟨iId.inv.app oPcR1, iId.hom.app oPcR1, iId.inv_hom_id_app oPcR1,
        iId.hom_inv_id_app oPcR1⟩ : oPcR1 ≅ G.obj oPcR1) ≪≫ isoC2 ≪≫ isoBR).hom ≫ pcR2 =
      (((ofSq0_2 ≫ iId.inv.app oC0) ≫ descentR) ≫ ρBR) := by
  have hnatP0 : iId.inv.app oP0 ≫ G.map p0_2 = p0_2 ≫ iId.inv.app oCbar0 := by
    have h := iId.inv.naturality p0_2
    simp only [Functor.id_map] at h
    exact h.symm
  have hnatPcR1 : iId.inv.app oPcR1 ≫ G.map pcR1_2 = pcR1_2 ≫ iId.inv.app oBbarW2 := by
    have h := iId.inv.naturality pcR1_2
    simp only [Functor.id_map] at h
    exact h.symm
  have hnatR0 : iId.inv.app oC0 ≫ G.map rQ0 = rQ0 ≫ iId.inv.app oCbar0 := by
    have h := iId.inv.naturality rQ0
    simp only [Functor.id_map] at h
    exact h.symm
  have hstepR : ((⟨iId.inv.app oP0, iId.hom.app oP0, iId.inv_hom_id_app oP0,
        iId.hom_inv_id_app oP0⟩ : oP0 ≅ G.obj oP0) ≪≫ isoC1 ≪≫ isoT1R ≪≫
      (⟨iId.inv.app oPcR1, iId.hom.app oPcR1, iId.inv_hom_id_app oPcR1,
        iId.hom_inv_id_app oPcR1⟩ : oPcR1 ≅ G.obj oPcR1) ≪≫ isoC2 ≪≫ isoBR).hom ≫ pcR2 =
      p0_2 ≫ iId.inv.app oCbar0 ≫ cotW ≫ ρw := by
    have v0 : ((⟨iId.inv.app oP0, iId.hom.app oP0, iId.inv_hom_id_app oP0,
        iId.hom_inv_id_app oP0⟩ : oP0 ≅ G.obj oP0) ≪≫ isoC1 ≪≫ isoT1R ≪≫
      (⟨iId.inv.app oPcR1, iId.hom.app oPcR1, iId.inv_hom_id_app oPcR1,
        iId.hom_inv_id_app oPcR1⟩ : oPcR1 ≅ G.obj oPcR1) ≪≫ isoC2 ≪≫ isoBR).hom ≫ pcR2 =
        (((((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫ iId.inv.app oPcR1) ≫
          isoC2.hom) ≫ isoBR.hom) ≫ pcR2 := by
      simp only [Iso.trans_hom, Category.assoc]
    have v1 : (((((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫ iId.inv.app oPcR1) ≫
          isoC2.hom) ≫ isoBR.hom) ≫ pcR2 =
        ((((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫ iId.inv.app oPcR1) ≫
          (isoC2.hom ≫ isoBR.hom ≫ pcR2)) :=
      (Category.assoc _ _ _).trans (Category.assoc _ _ _)
    have v2 : ((((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫ iId.inv.app oPcR1) ≫
          (isoC2.hom ≫ isoBR.hom ≫ pcR2)) =
        ((((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫ iId.inv.app oPcR1) ≫
          (isoC2.hom ≫ rwPcR1_2)) :=
      congrArg (fun z => ((((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫
        iId.inv.app oPcR1) ≫ (isoC2.hom ≫ z))) hisoBR
    have v3 : ((((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫ iId.inv.app oPcR1) ≫
          (isoC2.hom ≫ rwPcR1_2)) =
        (((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫
          (iId.inv.app oPcR1 ≫ (isoC2.hom ≫ rwPcR1_2))) :=
      (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
    have v4 : (((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫
          (iId.inv.app oPcR1 ≫ (isoC2.hom ≫ rwPcR1_2))) =
        (((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫
          (iId.inv.app oPcR1 ≫ (G.map pcR1_2 ≫ cotRw))) :=
      congrArg (fun z => (((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫
        (iId.inv.app oPcR1 ≫ z))) hisoC2
    have v5 : (((iId.inv.app oP0 ≫ isoC1.hom) ≫ isoT1R.hom) ≫
          (iId.inv.app oPcR1 ≫ (G.map pcR1_2 ≫ cotRw))) =
        ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ (iId.inv.app oPcR1 ≫ (G.map pcR1_2 ≫ cotRw)))) :=
      Category.assoc _ _ _
    have v6 : ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ (iId.inv.app oPcR1 ≫ (G.map pcR1_2 ≫ cotRw)))) =
        ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ ((iId.inv.app oPcR1 ≫ G.map pcR1_2) ≫ cotRw))) :=
      congrArg (fun z => (iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ z))
        (Category.assoc _ _ _).symm
    have v7 : ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ ((iId.inv.app oPcR1 ≫ G.map pcR1_2) ≫ cotRw))) =
        ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ ((pcR1_2 ≫ iId.inv.app oBbarW2) ≫ cotRw))) :=
      congrArg (fun z => (iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ (z ≫ cotRw))) hnatPcR1
    have v8 : ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ ((pcR1_2 ≫ iId.inv.app oBbarW2) ≫ cotRw))) =
        ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ (pcR1_2 ≫ (iId.inv.app oBbarW2 ≫ cotRw)))) :=
      congrArg (fun z => (iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ z)) (Category.assoc _ _ _)
    have v9 : ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (isoT1R.hom ≫ (pcR1_2 ≫ (iId.inv.app oBbarW2 ≫ cotRw)))) =
        ((iId.inv.app oP0 ≫ isoC1.hom) ≫ ((isoT1R.hom ≫ pcR1_2) ≫ (iId.inv.app oBbarW2 ≫ cotRw))) :=
      congrArg (fun z => (iId.inv.app oP0 ≫ isoC1.hom) ≫ z) (Category.assoc _ _ _).symm
    have v10 : ((iId.inv.app oP0 ≫ isoC1.hom) ≫ ((isoT1R.hom ≫ pcR1_2) ≫ (iId.inv.app oBbarW2 ≫ cotRw))) =
        ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (pwP0_2 ≫ (iId.inv.app oBbarW2 ≫ cotRw))) :=
      congrArg (fun z => (iId.inv.app oP0 ≫ isoC1.hom) ≫ (z ≫ (iId.inv.app oBbarW2 ≫ cotRw))) hisoT1R
    have v11 : ((iId.inv.app oP0 ≫ isoC1.hom) ≫ (pwP0_2 ≫ (iId.inv.app oBbarW2 ≫ cotRw))) =
        (iId.inv.app oP0 ≫ (isoC1.hom ≫ (pwP0_2 ≫ (iId.inv.app oBbarW2 ≫ cotRw)))) :=
      Category.assoc _ _ _
    have v12 : (iId.inv.app oP0 ≫ (isoC1.hom ≫ (pwP0_2 ≫ (iId.inv.app oBbarW2 ≫ cotRw)))) =
        (iId.inv.app oP0 ≫ ((isoC1.hom ≫ pwP0_2) ≫ (iId.inv.app oBbarW2 ≫ cotRw))) :=
      congrArg (fun z => iId.inv.app oP0 ≫ z) (Category.assoc _ _ _).symm
    have v13 : (iId.inv.app oP0 ≫ ((isoC1.hom ≫ pwP0_2) ≫ (iId.inv.app oBbarW2 ≫ cotRw))) =
        (iId.inv.app oP0 ≫ ((G.map p0_2 ≫ cotW) ≫ (iId.inv.app oBbarW2 ≫ cotRw))) :=
      congrArg (fun z => iId.inv.app oP0 ≫ (z ≫ (iId.inv.app oBbarW2 ≫ cotRw))) hisoC1
    have v14 : (iId.inv.app oP0 ≫ ((G.map p0_2 ≫ cotW) ≫ (iId.inv.app oBbarW2 ≫ cotRw))) =
        (iId.inv.app oP0 ≫ (G.map p0_2 ≫ (cotW ≫ (iId.inv.app oBbarW2 ≫ cotRw)))) :=
      congrArg (fun z => iId.inv.app oP0 ≫ z) (Category.assoc _ _ _)
    have v15 : (iId.inv.app oP0 ≫ (G.map p0_2 ≫ (cotW ≫ (iId.inv.app oBbarW2 ≫ cotRw)))) =
        ((iId.inv.app oP0 ≫ G.map p0_2) ≫ (cotW ≫ (iId.inv.app oBbarW2 ≫ cotRw))) :=
      (Category.assoc _ _ _).symm
    have v16 : ((iId.inv.app oP0 ≫ G.map p0_2) ≫ (cotW ≫ (iId.inv.app oBbarW2 ≫ cotRw))) =
        ((p0_2 ≫ iId.inv.app oCbar0) ≫ (cotW ≫ (iId.inv.app oBbarW2 ≫ cotRw))) :=
      congrArg (fun z => z ≫ (cotW ≫ (iId.inv.app oBbarW2 ≫ cotRw))) hnatP0
    have v17 : ((p0_2 ≫ iId.inv.app oCbar0) ≫ (cotW ≫ (iId.inv.app oBbarW2 ≫ cotRw))) =
        p0_2 ≫ iId.inv.app oCbar0 ≫ cotW ≫ ρw :=
      (Category.assoc _ _ _).trans
        (congrArg (fun z => p0_2 ≫ iId.inv.app oCbar0 ≫ cotW ≫ z) hρw.symm)
    exact v0.trans (v1.trans (v2.trans (v3.trans (v4.trans (v5.trans (v6.trans (v7.trans (v8.trans (v9.trans (v10.trans (v11.trans (v12.trans (v13.trans (v14.trans (v15.trans (v16.trans v17))))))))))))))))
  have hRHS2R : (((ofSq0_2 ≫ iId.inv.app oC0) ≫ descentR) ≫ ρBR) =
      p0_2 ≫ iId.inv.app oCbar0 ≫ cotW ≫ ρw := by
    have t1 : (((ofSq0_2 ≫ iId.inv.app oC0) ≫ descentR) ≫ ρBR) =
        ((((p0_2 ≫ rQ0inv) ≫ iId.inv.app oC0) ≫ descentR) ≫ ρBR) :=
      congrArg (· ≫ ρBR) (congrArg (· ≫ descentR) hk02eq)
    have t2 : ((((p0_2 ≫ rQ0inv) ≫ iId.inv.app oC0) ≫ descentR) ≫ ρBR) =
        (((p0_2 ≫ rQ0inv) ≫ iId.inv.app oC0) ≫ (descentR ≫ ρBR)) :=
      Category.assoc _ _ _
    have t3 : (((p0_2 ≫ rQ0inv) ≫ iId.inv.app oC0) ≫ (descentR ≫ ρBR)) =
        ((p0_2 ≫ rQ0inv) ≫ (iId.inv.app oC0 ≫ (descentR ≫ ρBR))) :=
      Category.assoc _ _ _
    have t4 : ((p0_2 ≫ rQ0inv) ≫ (iId.inv.app oC0 ≫ (descentR ≫ ρBR))) =
        p0_2 ≫ (rQ0inv ≫ (iId.inv.app oC0 ≫ (descentR ≫ ρBR))) :=
      Category.assoc _ _ _
    have t5 : p0_2 ≫ (rQ0inv ≫ (iId.inv.app oC0 ≫ (descentR ≫ ρBR))) =
        p0_2 ≫ (rQ0inv ≫ (iId.inv.app oC0 ≫ (G.map rQ0 ≫ (cotW ≫ ρw)))) :=
      congrArg (fun z => p0_2 ≫ (rQ0inv ≫ (iId.inv.app oC0 ≫ z))) hH2eq
    have t6 : p0_2 ≫ (rQ0inv ≫ (iId.inv.app oC0 ≫ (G.map rQ0 ≫ (cotW ≫ ρw)))) =
        p0_2 ≫ (rQ0inv ≫ ((iId.inv.app oC0 ≫ G.map rQ0) ≫ (cotW ≫ ρw))) :=
      congrArg (fun z => p0_2 ≫ (rQ0inv ≫ z)) (Category.assoc _ _ _).symm
    have t7 : p0_2 ≫ (rQ0inv ≫ ((iId.inv.app oC0 ≫ G.map rQ0) ≫ (cotW ≫ ρw))) =
        p0_2 ≫ (rQ0inv ≫ ((rQ0 ≫ iId.inv.app oCbar0) ≫ (cotW ≫ ρw))) :=
      congrArg (fun z => p0_2 ≫ (rQ0inv ≫ (z ≫ (cotW ≫ ρw)))) hnatR0
    have t8 : p0_2 ≫ (rQ0inv ≫ ((rQ0 ≫ iId.inv.app oCbar0) ≫ (cotW ≫ ρw))) =
        p0_2 ≫ (rQ0inv ≫ (rQ0 ≫ (iId.inv.app oCbar0 ≫ (cotW ≫ ρw)))) :=
      congrArg (fun z => p0_2 ≫ (rQ0inv ≫ z)) (Category.assoc _ _ _)
    have t9 : p0_2 ≫ (rQ0inv ≫ (rQ0 ≫ (iId.inv.app oCbar0 ≫ (cotW ≫ ρw)))) =
        p0_2 ≫ ((rQ0inv ≫ rQ0) ≫ (iId.inv.app oCbar0 ≫ (cotW ≫ ρw))) :=
      congrArg (fun z => p0_2 ≫ z) (Category.assoc _ _ _).symm
    have t10 : p0_2 ≫ ((rQ0inv ≫ rQ0) ≫ (iId.inv.app oCbar0 ≫ (cotW ≫ ρw))) =
        p0_2 ≫ ((𝟙 oCbar0) ≫ (iId.inv.app oCbar0 ≫ (cotW ≫ ρw))) :=
      congrArg (fun z => p0_2 ≫ z) (congrArg (· ≫ (iId.inv.app oCbar0 ≫ (cotW ≫ ρw))) hrInv)
    have t11 : p0_2 ≫ ((𝟙 oCbar0) ≫ (iId.inv.app oCbar0 ≫ (cotW ≫ ρw))) =
        p0_2 ≫ iId.inv.app oCbar0 ≫ cotW ≫ ρw :=
      congrArg (fun z => p0_2 ≫ z) (Category.id_comp _)
    exact t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (t10.trans t11)))))))))
  exact hstepR.trans hRHS2R.symm

end HodgeAtoms.Stack
