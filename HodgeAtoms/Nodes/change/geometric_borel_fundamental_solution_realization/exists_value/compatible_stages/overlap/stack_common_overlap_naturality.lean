module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.common_overlap_naturality
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Abstract naturality of the common comparison space and its overlap map under base change of
the first factor `u : X ⟶ Y` over `Z` with 2-cell `θ : u ≫ qY ≅ qX`. -/
theorem exists_twoFibreProductBaseChange_common_map {S : Scheme.{u}} {Z X Y A C : StackOver S}
    (qX : StackOver.Hom X Z) (qY : StackOver.Hom Y Z)
    (a : StackOver.Hom A Z) (c : StackOver.Hom C Z)
    (u : StackOver.Hom X Y)
    (θ : @Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) _
      ((u.left : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≫
        (qY.left : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor))
      (qX.left : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor))
    (toOverlapX : StackOver.Hom
      (StackOver.twoFibreProduct (StackOver.twoFibreProductFst qX a)
        (StackOver.twoFibreProductFst qX c))
      (StackOver.twoFibreProduct a c))
    (toOverlapY : StackOver.Hom
      (StackOver.twoFibreProduct (StackOver.twoFibreProductFst qY a)
        (StackOver.twoFibreProductFst qY c))
      (StackOver.twoFibreProduct a c))
    (hOX : toOverlapX.left =
      twoFibreProductLift.{u, u + 1} a.left c.left
        ((StackOver.twoFibreProductFst (StackOver.twoFibreProductFst qX a)
            (StackOver.twoFibreProductFst qX c)).left.vcomp
          (StackOver.twoFibreProductSnd qX a).left)
        ((StackOver.twoFibreProductSnd (StackOver.twoFibreProductFst qX a)
            (StackOver.twoFibreProductFst qX c)).left.vcomp
          (StackOver.twoFibreProductSnd qX c).left)
        (overlapBaseCell.{u, u + 1, u, u + 1} qX.left a.left c.left))
    (hOY : toOverlapY.left =
      twoFibreProductLift.{u, u + 1} a.left c.left
        ((StackOver.twoFibreProductFst (StackOver.twoFibreProductFst qY a)
            (StackOver.twoFibreProductFst qY c)).left.vcomp
          (StackOver.twoFibreProductSnd qY a).left)
        ((StackOver.twoFibreProductSnd (StackOver.twoFibreProductFst qY a)
            (StackOver.twoFibreProductFst qY c)).left.vcomp
          (StackOver.twoFibreProductSnd qY c).left)
        (overlapBaseCell.{u, u + 1, u, u + 1} qY.left a.left c.left)) :
    let commonX := StackOver.twoFibreProduct (StackOver.twoFibreProductFst qX a)
      (StackOver.twoFibreProductFst qX c)
    let commonY := StackOver.twoFibreProduct (StackOver.twoFibreProductFst qY a)
      (StackOver.twoFibreProductFst qY c)
    ∃ F : StackOver.Hom commonX commonY,
      Nonempty ((F.left ≫ (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst qY a)
            (StackOver.twoFibreProductFst qY c)).left :
          commonX.X.toSchPseudofunctor ⟶ (StackOver.twoFibreProduct qY a).X.toSchPseudofunctor) ≅
        (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst qX a)
            (StackOver.twoFibreProductFst qX c)).left ≫
          (StackOver.twoFibreProductBaseChange qX qY a u θ).left) ∧
      Nonempty ((F.left ≫ (StackOver.twoFibreProductSnd (StackOver.twoFibreProductFst qY a)
            (StackOver.twoFibreProductFst qY c)).left :
          commonX.X.toSchPseudofunctor ⟶ (StackOver.twoFibreProduct qY c).X.toSchPseudofunctor) ≅
        (StackOver.twoFibreProductSnd (StackOver.twoFibreProductFst qX a)
            (StackOver.twoFibreProductFst qX c)).left ≫
          (StackOver.twoFibreProductBaseChange qX qY c u θ).left) ∧
      Nonempty ((F.left ≫ toOverlapY.left :
          commonX.X.toSchPseudofunctor ⟶ (StackOver.twoFibreProduct a c).X.toSchPseudofunctor) ≅
        toOverlapX.left) := by
  intro commonX commonY
  let pAX := StackOver.twoFibreProductFst qX a
  let pCX := StackOver.twoFibreProductFst qX c
  let pAY := StackOver.twoFibreProductFst qY a
  let pCY := StackOver.twoFibreProductFst qY c
  let qXl : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := qX.left
  let qYl : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := qY.left
  let al : A.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := a.left
  let cl : C.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := c.left
  let ul : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := u.left
  let pAXl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl al ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXl al
  let sAXl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl al ⟶ A.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXl al
  let pCXl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl cl ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXl cl
  let sCXl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl cl ⟶ C.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXl cl
  let pAYl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qYl al ⟶ Y.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qYl al
  let sAYl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qYl al ⟶ A.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qYl al
  let pCYl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qYl cl ⟶ Y.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qYl cl
  let sCYl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qYl cl ⟶ C.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qYl cl
  let AX := StackOver.twoFibreProductFst pAX pCX
  let CX := StackOver.twoFibreProductSnd pAX pCX
  let AXl : TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl al :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pAXl pCXl
  let CXl : TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl cl :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pAXl pCXl
  let AYl : TauCeti.Stack.twoFiberProduct.{u + 1, u} pAYl pCYl ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qYl al :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pAYl pCYl
  let CYl : TauCeti.Stack.twoFiberProduct.{u + 1, u} pAYl pCYl ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qYl cl :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pAYl pCYl
  let ma := StackOver.twoFibreProductBaseChange qX qY a u θ
  let mc := StackOver.twoFibreProductBaseChange qX qY c u θ
  let mal : TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl al ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qYl al := ma.left
  let mcl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl cl ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qYl cl := mc.left
  let legA : StackOver.Hom commonX (StackOver.twoFibreProduct qY a) :=
    StackOver.Hom.mk' (AXl ≫ mal)
      (fun U x => (ma.str_app U _).trans (AX.str_app U x))
  let legC : StackOver.Hom commonX (StackOver.twoFibreProduct qY c) :=
    StackOver.Hom.mk' (CXl ≫ mcl)
      (fun U x => (mc.str_app U _).trans (CX.str_app U x))
  have hma_left : mal = twoFibreProductLift.{u, u + 1} qYl al
      (pAXl ≫ ul) sAXl
      ((α_ pAXl ul qYl) ≪≫ Bicategory.whiskerLeftIso pAXl θ ≪≫
        twoFibreProductComm.{u, u + 1} qXl al) :=
    StackOver.twoFibreProductLiftWithCells_left qY a _ (StackOver.twoFibreProductSnd qX a) _
  have hmc_left : mcl = twoFibreProductLift.{u, u + 1} qYl cl
      (pCXl ≫ ul) sCXl
      ((α_ pCXl ul qYl) ≪≫ Bicategory.whiskerLeftIso pCXl θ ≪≫
        twoFibreProductComm.{u, u + 1} qXl cl) :=
    StackOver.twoFibreProductLiftWithCells_left qY c _ (StackOver.twoFibreProductSnd qX c) _
  have hma_fst : (mal ≫ pAYl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl al ⟶
      Y.X.toSchPseudofunctor) = pAXl ≫ ul := by
    rw [hma_left]
    exact twoFiberProductLift_fst qYl al (pAXl ≫ ul) sAXl _
  have hmc_fst : (mcl ≫ pCYl : TauCeti.Stack.twoFiberProduct.{u + 1, u} qXl cl ⟶
      Y.X.toSchPseudofunctor) = pCXl ≫ ul := by
    rw [hmc_left]
    exact twoFiberProductLift_fst qYl cl (pCXl ≫ ul) sCXl _
  have hlegA_pAY : ((AXl ≫ mal) ≫ pAYl :
      TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶ Y.X.toSchPseudofunctor) =
      (AXl ≫ pAXl) ≫ ul := by
    calc ((AXl ≫ mal) ≫ pAYl :
            TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶ Y.X.toSchPseudofunctor)
        = AXl ≫ (mal ≫ pAYl) := strongTrans_vcomp_assoc AXl mal pAYl
      _ = AXl ≫ (pAXl ≫ ul) := by rw [hma_fst]
      _ = (AXl ≫ pAXl) ≫ ul := (strongTrans_vcomp_assoc AXl pAXl ul).symm
  have hlegC_pCY : ((CXl ≫ mcl) ≫ pCYl :
      TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶ Y.X.toSchPseudofunctor) =
      (CXl ≫ pCXl) ≫ ul := by
    calc ((CXl ≫ mcl) ≫ pCYl :
            TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶ Y.X.toSchPseudofunctor)
        = CXl ≫ (mcl ≫ pCYl) := strongTrans_vcomp_assoc CXl mcl pCYl
      _ = CXl ≫ (pCXl ≫ ul) := by rw [hmc_fst]
      _ = (CXl ≫ pCXl) ≫ ul := (strongTrans_vcomp_assoc CXl pCXl ul).symm
  let cellF : ((AXl ≫ mal) ≫ pAYl :
        TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶ Y.X.toSchPseudofunctor) ≅
      ((CXl ≫ mcl) ≫ pCYl :
        TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶ Y.X.toSchPseudofunctor) :=
    eqToIso hlegA_pAY ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} pAXl pCXl) ul ≪≫
      (eqToIso hlegC_pCY).symm
  let E := StackOver.twoFibreProductLiftWithCells pAY pCY legA legC cellF
  refine ⟨E.1, ⟨E.2.1⟩, ⟨E.2.2⟩, ?_⟩
  have cellF_comp_heq : ∀ {K₁ Y₁ : SchPseudofunctor.{u}}
      {f₁ g₁ g₂ f₂ : K₁ ⟶ Y₁} (e : g₁ ≅ g₂) (h₁ : f₁ = g₁) (h₂ : f₂ = g₂)
      (c : f₁ ≅ f₂) (hc : c = eqToIso h₁ ≪≫ e ≪≫ (eqToIso h₂).symm)
      (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K₁.obj V),
      HEq ((c.hom.as.app V).toNatTrans.app k)
        ((e.hom.as.app V).toNatTrans.app k) := by
    intro K₁ Y₁ f₁ g₁ g₂ f₂ e h₁ h₂ c hc V k
    subst hc h₁ h₂
    simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
    exact HEq.rfl
  have whiskerRight_comm_app :
      ∀ {A₁ B₁ C₁ D₁ : SchPseudofunctor.{u}} (f₁ : A₁ ⟶ C₁) (g₁ : B₁ ⟶ C₁) (v₁ : C₁ ⟶ D₁)
        (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f₁ g₁).obj V),
        (((Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} f₁ g₁) v₁).hom.as.app V).toNatTrans.app k) =
          (v₁.app V).toFunctor.map k.iso.hom := by
    intro A₁ B₁ C₁ D₁ f₁ g₁ v₁ V k
    change (v₁.app V).toFunctor.map
      (((twoFibreProductComm.{u, u + 1} f₁ g₁).hom.as.app V).toNatTrans.app k) = _
    exact congrArg (v₁.app V).toFunctor.map
      (TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} f₁ g₁ V k)
  have hcellF : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl).obj V),
      HEq ((cellF.hom.as.app V).toNatTrans.app k) ((ul.app V).toFunctor.map k.iso.hom) := by
    intro V k
    have h1 := cellF_comp_heq
      (Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} pAXl pCXl) ul)
      hlegA_pAY hlegC_pCY cellF rfl V k
    exact h1.trans (heq_of_eq (whiskerRight_comm_app pAXl pCXl ul V k))
  have hE_left : (E.1.left : TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} pAYl pCYl) =
      twoFibreProductLift.{u, u + 1} pAYl pCYl (AXl ≫ mal) (CXl ≫ mcl) cellF :=
    StackOver.twoFibreProductLiftWithCells_left pAY pCY legA legC cellF
  have lift_congr : ∀ {F₁ G₁ H₁ K₁ : SchPseudofunctor.{u}} (f₁ : F₁ ⟶ G₁) (g₁ : H₁ ⟶ G₁)
      {A₁ A₂ : K₁ ⟶ F₁} {B₁ B₂ : K₁ ⟶ H₁}
      (hA : A₁ = A₂) (hB : B₁ = B₂)
      (θ₁ : A₁ ≫ f₁ ≅ B₁ ≫ g₁) (θ₂ : A₂ ≫ f₁ ≅ B₂ ≫ g₁),
      HEq θ₁ θ₂ →
      twoFibreProductLift.{u, u + 1} f₁ g₁ A₁ B₁ θ₁ =
        twoFibreProductLift.{u, u + 1} f₁ g₁ A₂ B₂ θ₂ := by
    intro F₁ G₁ H₁ K₁ f₁ g₁ A₁ A₂ B₁ B₂ hA hB θ₁ θ₂ hθ
    subst hA hB
    cases eq_of_heq hθ
    rfl
  have hOX' : (toOverlapX.left : TauCeti.Stack.twoFiberProduct.{u + 1, u} pAXl pCXl ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} al cl) =
      twoFibreProductLift.{u, u + 1} al cl (AXl.vcomp sAXl) (CXl.vcomp sCXl)
        (overlapBaseCell.{u, u + 1, u, u + 1} qXl al cl) :=
    hOX.trans (lift_congr al cl
      (congrArg₂ Pseudofunctor.StrongTrans.vcomp (Over.homMk_left _ _) (Over.homMk_left _ _))
      (congrArg₂ Pseudofunctor.StrongTrans.vcomp (Over.homMk_left _ _) (Over.homMk_left _ _))
      _ _ HEq.rfl)
  have hOY' : (toOverlapY.left : TauCeti.Stack.twoFiberProduct.{u + 1, u} pAYl pCYl ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} al cl) =
      twoFibreProductLift.{u, u + 1} al cl (AYl.vcomp sAYl) (CYl.vcomp sCYl)
        (overlapBaseCell.{u, u + 1, u, u + 1} qYl al cl) :=
    hOY.trans (lift_congr al cl
      (congrArg₂ Pseudofunctor.StrongTrans.vcomp (Over.homMk_left _ _) (Over.homMk_left _ _))
      (congrArg₂ Pseudofunctor.StrongTrans.vcomp (Over.homMk_left _ _) (Over.homMk_left _ _))
      _ _ HEq.rfl)
  have hEq : (E.1.left ≫ toOverlapY.left : commonX.X.toSchPseudofunctor ⟶
      (StackOver.twoFibreProduct a c).X.toSchPseudofunctor) = toOverlapX.left :=
    (congrArg₂ Pseudofunctor.StrongTrans.vcomp hE_left hOY').trans
      ((twoFibreProductBaseChange_common_overlap qXl qYl al cl ul θ
        mal mcl hma_left hmc_left cellF hcellF).trans hOX'.symm)
  rw [hEq]
  exact ⟨Iso.refl _⟩

end HodgeAtoms.Stack
