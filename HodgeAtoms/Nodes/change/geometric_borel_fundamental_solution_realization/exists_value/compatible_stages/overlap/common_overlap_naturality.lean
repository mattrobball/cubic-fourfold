module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] Pseudofunctor.StrongTrans.homCategory

universe u

/-- On strong transformations between pseudofunctors of schemes, the lift between iterated
2-fibre products induced by a morphism `u : X ⟶ Y` over `Z` (with 2-cell `θ : u ≫ qY ≅ qX`)
strictly commutes with the canonical overlap maps to `A ×_Z C`, provided the comparison cell
acts on objects by `u`. -/
theorem twoFibreProductBaseChange_common_overlap {Z X Y A C : SchPseudofunctor.{u}}
    (qX : X ⟶ Z) (qY : Y ⟶ Z) (a : A ⟶ Z) (c : C ⟶ Z) (u : X ⟶ Y)
    (θ : u ≫ qY ≅ qX)
    (mA : TauCeti.Stack.twoFiberProduct.{u + 1, u} qX a ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qY a)
    (mC : TauCeti.Stack.twoFiberProduct.{u + 1, u} qX c ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qY c)
    (hmA : mA = twoFibreProductLift.{u, u + 1} qY a
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a ≫ u)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX a)
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a) u qY) ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a) θ ≪≫
        twoFibreProductComm.{u, u + 1} qX a))
    (hmC : mC = twoFibreProductLift.{u, u + 1} qY c
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c ≫ u)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX c)
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) u qY) ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) θ ≪≫
        twoFibreProductComm.{u, u + 1} qX c))
    (cellF :
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) ≫ mA) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY a ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) ≫ mC) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c)
    (hcellF : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c)).obj V),
      HEq ((cellF.hom.as.app V).toNatTrans.app k) ((u.app V).toFunctor.map k.iso.hom)) :
    (twoFibreProductLift.{u, u + 1}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY a)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) ≫ mA)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c) ≫ mC)
        cellF).vcomp
      (twoFibreProductLift.{u, u + 1} a c
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY a)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c)).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY a))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY a)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c)).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY c))
        (overlapBaseCell.{u, u + 1, u, u + 1} qY a c)) =
      twoFibreProductLift.{u, u + 1} a c
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c)).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX a))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c)).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX c))
        (overlapBaseCell.{u, u + 1, u, u + 1} qX a c) := by
  subst hmA hmC
  let pAX := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX a
  let sAX := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX a
  let pCX := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX c
  let sCX := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX c
  let pAY := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY a
  let sAY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY a
  let pCY := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY c
  let sCY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY c
  let cellAcone := (α_ pAX u qY) ≪≫ Bicategory.whiskerLeftIso pAX θ ≪≫
    twoFibreProductComm.{u, u + 1} qX a
  let cellCcone := (α_ pCX u qY) ≪≫ Bicategory.whiskerLeftIso pCX θ ≪≫
    twoFibreProductComm.{u, u + 1} qX c
  let mA := twoFibreProductLift.{u, u + 1} qY a (pAX ≫ u) sAX cellAcone
  let mC := twoFibreProductLift.{u, u + 1} qY c (pCX ≫ u) sCX cellCcone
  let AX := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pAX pCX
  let CX := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pAX pCX
  let AY := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pAY pCY
  let CY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pAY pCY
  let legA := AX ≫ mA
  let legC := CX ≫ mC
  let F := twoFibreProductLift.{u, u + 1} pAY pCY legA legC cellF
  let OX := twoFibreProductLift.{u, u + 1} a c (AX.vcomp sAX) (CX.vcomp sCX)
    (overlapBaseCell.{u, u + 1, u, u + 1} qX a c)
  let OY := twoFibreProductLift.{u, u + 1} a c (AY.vcomp sAY) (CY.vcomp sCY)
    (overlapBaseCell.{u, u + 1, u, u + 1} qY a c)
  let ofst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a c
  let osnd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a c
  have hF_AY : F.vcomp AY = legA := twoFiberProductLift_fst pAY pCY legA legC cellF
  have hF_CY : F.vcomp CY = legC := twoFiberProductLift_snd pAY pCY legA legC cellF
  have hmA_sAY : mA.vcomp sAY = sAX := twoFiberProductLift_snd qY a (pAX ≫ u) sAX cellAcone
  have hmC_sCY : mC.vcomp sCY = sCX := twoFiberProductLift_snd qY c (pCX ≫ u) sCX cellCcone
  have hOY_fst : OY.vcomp ofst = AY.vcomp sAY :=
    twoFiberProductLift_fst a c (AY.vcomp sAY) (CY.vcomp sCY) _
  have hOY_snd : OY.vcomp osnd = CY.vcomp sCY :=
    twoFiberProductLift_snd a c (AY.vcomp sAY) (CY.vcomp sCY) _
  have hOX_fst : OX.vcomp ofst = AX.vcomp sAX :=
    twoFiberProductLift_fst a c (AX.vcomp sAX) (CX.vcomp sCX) _
  have hOX_snd : OX.vcomp osnd = CX.vcomp sCX :=
    twoFiberProductLift_snd a c (AX.vcomp sAX) (CX.vcomp sCX) _
  have hproj_fst : (F.vcomp OY).vcomp ofst = OX.vcomp ofst := by
    rw [strongTrans_vcomp_assoc F OY ofst, hOY_fst,
      ← strongTrans_vcomp_assoc F AY sAY, hF_AY]
    show (AX.vcomp mA).vcomp sAY = _
    rw [strongTrans_vcomp_assoc AX mA sAY, hmA_sAY, hOX_fst]
  have hproj_snd : (F.vcomp OY).vcomp osnd = OX.vcomp osnd := by
    rw [strongTrans_vcomp_assoc F OY osnd, hOY_snd,
      ← strongTrans_vcomp_assoc F CY sCY, hF_CY]
    show (CX.vcomp mC).vcomp sCY = _
    rw [strongTrans_vcomp_assoc CX mC sCY, hmC_sCY, hOX_snd]
  have heq_eqToHom_comp : ∀ {D : Type (u + 1)} [Category.{u} D] {a₁ a₂ b₁ b₂ : D}
      (ha : a₁ = a₂) (hb : b₂ = b₁) (m : a₂ ⟶ b₂),
      HEq (eqToHom ha ≫ m ≫ eqToHom hb) m := by
    intro D _ a₁ a₂ b₁ b₂ ha hb m
    subst ha hb
    simp
  have eq_of_heq_hom : ∀ {D : Type (u + 1)} [Category.{u} D] {a₁ a₂ b₁ b₂ : D}
      (ha : a₁ = a₂) (hb : b₁ = b₂) {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂},
      HEq f g → f = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
    intro D _ a₁ a₂ b₁ b₂ ha hb f g h
    subst ha hb
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq h
  have overlap_iso_cancel : ∀ {C₁ D₁ : Type (u + 1)} [Category.{u} C₁] [Category.{u} D₁]
      (F₁ G₁ : C₁ ⥤ D₁) (η : F₁ ≅ G₁)
      {x₁ x₂ : C₁} {a₀ c₀ : D₁}
      (isoA : G₁.obj x₁ ≅ a₀) (isoC : G₁.obj x₂ ≅ c₀) (isoX : x₁ ≅ x₂)
      {y₁ y₂ a₁ c₁ : D₁}
      (hy₁ : y₁ = F₁.obj x₁) (hy₂ : y₂ = F₁.obj x₂)
      (ha : a₁ = a₀) (hc : c₁ = c₀)
      (isoYA : y₁ ≅ a₁) (isoYC : y₂ ≅ c₁) (isoYX : y₁ ⟶ y₂),
      isoYA.hom = eqToHom hy₁ ≫ (η.hom.app x₁ ≫ isoA.hom) ≫ eqToHom ha.symm →
      isoYC.hom = eqToHom hy₂ ≫ (η.hom.app x₂ ≫ isoC.hom) ≫ eqToHom hc.symm →
      isoYX = eqToHom hy₁ ≫ F₁.map isoX.hom ≫ eqToHom hy₂.symm →
      HEq (isoYA.inv ≫ isoYX ≫ isoYC.hom) (isoA.inv ≫ G₁.map isoX.hom ≫ isoC.hom) := by
    intro C₁ D₁ _ _ F₁ G₁ η x₁ x₂ a₀ c₀ isoA isoC isoX y₁ y₂ a₁ c₁ hy₁ hy₂ ha hc
      isoYA isoYC isoYX hYA hYC hYX
    subst hy₁ hy₂ ha hc
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hYA hYC hYX
    have hYA_inv : isoYA.inv = isoA.inv ≫ η.inv.app x₁ := by
      calc isoYA.inv
          = isoYA.inv ≫ (isoYA.hom ≫ isoA.inv ≫ η.inv.app x₁) := by
            rw [hYA, Category.assoc, ← Category.assoc isoA.hom, isoA.hom_inv_id,
              Category.id_comp, η.hom_inv_id_app, Category.comp_id]
        _ = isoA.inv ≫ η.inv.app x₁ := by
            rw [← Category.assoc, isoYA.inv_hom_id, Category.id_comp]
    rw [hYA_inv, hYX, hYC]
    refine heq_of_eq ?_
    simp only [Category.assoc]
    have hnat := η.hom.naturality isoX.hom
    rw [← Category.assoc (F₁.map isoX.hom), hnat, Category.assoc]
    rw [← Category.assoc (η.inv.app x₁), η.inv_hom_id_app x₁, Category.id_comp]
  refine HodgeAtoms.twoFiberProduct_hom_ext hproj_fst hproj_snd ?_
  intro V k
  let y := (F.app V).toFunctor.obj k
  have hL : HEq (((F.vcomp OY).app V).toFunctor.obj k).iso.hom
      (y.fst.iso.inv ≫ (qY.app V).toFunctor.map y.iso.hom ≫ y.snd.iso.hom) := by
    change HEq (((OY.app V).toFunctor.obj y).iso.hom) _
    have h1 := twoFibreProductLift_app_obj_iso_hom.{u, u + 1, u, u + 1} a c
      (AY.vcomp sAY) (CY.vcomp sCY)
      (overlapBaseCell.{u, u + 1, u, u + 1} qY a c) V y
    have h2 := overlapBaseCell_hom_app.{u, u + 1, u, u + 1} qY a c V y
    exact ((heq_of_eq h1).trans (heq_eqToHom_comp _ _ _)).trans (heq_of_eq h2)
  have hR : HEq ((OX.app V).toFunctor.obj k).iso.hom
      (k.fst.iso.inv ≫ (qX.app V).toFunctor.map k.iso.hom ≫ k.snd.iso.hom) := by
    have h1 := twoFibreProductLift_app_obj_iso_hom.{u, u + 1, u, u + 1} a c
      (AX.vcomp sAX) (CX.vcomp sCX)
      (overlapBaseCell.{u, u + 1, u, u + 1} qX a c) V k
    have h2 := overlapBaseCell_hom_app.{u, u + 1, u, u + 1} qX a c V k
    exact ((heq_of_eq h1).trans (heq_eqToHom_comp _ _ _)).trans (heq_of_eq h2)
  have hy_fst : y.fst = (mA.app V).toFunctor.obj k.fst :=
    twoFibreProductLift_app_obj_fst.{u, u + 1, u, u + 1} pAY pCY legA legC cellF V k
  have hy_snd : y.snd = (mC.app V).toFunctor.obj k.snd :=
    twoFibreProductLift_app_obj_snd.{u, u + 1, u, u + 1} pAY pCY legA legC cellF V k
  have h_yfst_fst : y.fst.fst = (u.app V).toFunctor.obj k.fst.fst :=
    (congrArg (·.fst) hy_fst).trans
      (twoFibreProductLift_app_obj_fst.{u, u + 1, u, u + 1} qY a (pAX ≫ u) sAX cellAcone V k.fst)
  have h_yfst_snd : y.fst.snd = k.fst.snd :=
    (congrArg (·.snd) hy_fst).trans
      (twoFibreProductLift_app_obj_snd.{u, u + 1, u, u + 1} qY a (pAX ≫ u) sAX cellAcone V k.fst)
  have h_ysnd_fst : y.snd.fst = (u.app V).toFunctor.obj k.snd.fst :=
    (congrArg (·.fst) hy_snd).trans
      (twoFibreProductLift_app_obj_fst.{u, u + 1, u, u + 1} qY c (pCX ≫ u) sCX cellCcone V k.snd)
  have h_ysnd_snd : y.snd.snd = k.snd.snd :=
    (congrArg (·.snd) hy_snd).trans
      (twoFibreProductLift_app_obj_snd.{u, u + 1, u, u + 1} qY c (pCX ≫ u) sCX cellCcone V k.snd)
  have hy_iso_heq : HEq y.iso.hom ((u.app V).toFunctor.map k.iso.hom) :=
    ((heq_of_eq (twoFibreProductLift_app_obj_iso_hom.{u, u + 1, u, u + 1} pAY pCY legA legC cellF V k)).trans
      (heq_eqToHom_comp _ _ _)).trans (hcellF V k)
  have hy_iso : y.iso.hom =
      eqToHom h_yfst_fst ≫ (u.app V).toFunctor.map k.iso.hom ≫ eqToHom h_ysnd_fst.symm :=
    eq_of_heq_hom h_yfst_fst h_ysnd_fst hy_iso_heq
  have map_eqToHom_comp : ∀ {C₁ D₁ : Type (u + 1)} [Category.{u} C₁] [Category.{u} D₁]
      (G₁ : C₁ ⥤ D₁) {x₁ x₂ y₁ y₂ : C₁} (hx : x₁ = x₂) (hy : y₁ = y₂)
      (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂),
      f = eqToHom hx ≫ g ≫ eqToHom hy.symm →
      G₁.map f = eqToHom (congrArg G₁.obj hx) ≫ G₁.map g ≫ eqToHom (congrArg G₁.obj hy).symm := by
    intro C₁ D₁ _ _ G₁ x₁ x₂ y₁ y₂ hx hy f g hf
    subst hx hy
    simp [hf]
  have hYX : (qY.app V).toFunctor.map y.iso.hom =
      eqToHom (congrArg (qY.app V).toFunctor.obj h_yfst_fst) ≫
        ((u.app V).toFunctor ⋙ (qY.app V).toFunctor).map k.iso.hom ≫
        eqToHom (congrArg (qY.app V).toFunctor.obj h_ysnd_fst).symm :=
    map_eqToHom_comp (qY.app V).toFunctor h_yfst_fst h_ysnd_fst y.iso.hom
      ((u.app V).toFunctor.map k.iso.hom) hy_iso
  let η : (u.app V).toFunctor ⋙ (qY.app V).toFunctor ≅ (qX.app V).toFunctor :=
    { hom := (θ.hom.as.app V).toNatTrans
      inv := (θ.inv.as.app V).toNatTrans
      hom_inv_id := congrArg (fun m => (m.as.app V).toNatTrans) θ.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app V).toNatTrans) θ.inv_hom_id }
  have hη_app : ∀ x : X.obj V, η.hom.app x = (θ.hom.as.app V).toNatTrans.app x := fun _ => rfl
  have hcellA_app : ((cellAcone.hom.as.app V).toNatTrans.app k.fst) =
      η.hom.app k.fst.fst ≫ k.fst.iso.hom := by
    rw [hη_app]
    simp only [cellAcone, Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    have hisoA : ((twoFibreProductComm.{u, u + 1} qX a).hom.as.app V).toNatTrans.app k.fst =
        k.fst.iso.hom :=
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} qX a V k.fst
    change 𝟙 _ ≫ (θ.hom.as.app V).toNatTrans.app k.fst.fst ≫
      ((twoFibreProductComm.{u, u + 1} qX a).hom.as.app V).toNatTrans.app k.fst = _
    rw [hisoA]
    exact Category.id_comp _
  have hcellC_app : ((cellCcone.hom.as.app V).toNatTrans.app k.snd) =
      η.hom.app k.snd.fst ≫ k.snd.iso.hom := by
    rw [hη_app]
    simp only [cellCcone, Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    have hisoC : ((twoFibreProductComm.{u, u + 1} qX c).hom.as.app V).toNatTrans.app k.snd =
        k.snd.iso.hom :=
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} qX c V k.snd
    change 𝟙 _ ≫ (θ.hom.as.app V).toNatTrans.app k.snd.fst ≫
      ((twoFibreProductComm.{u, u + 1} qX c).hom.as.app V).toNatTrans.app k.snd = _
    rw [hisoC]
    exact Category.id_comp _
  have hyfst_iso_heq : HEq y.fst.iso.hom (η.hom.app k.fst.fst ≫ k.fst.iso.hom) :=
    ((congr_arg_heq (fun t => t.iso.hom) hy_fst).trans
      ((heq_of_eq (twoFibreProductLift_app_obj_iso_hom.{u, u + 1, u, u + 1} qY a (pAX ≫ u) sAX cellAcone V k.fst)).trans
        (heq_eqToHom_comp _ _ _))).trans (heq_of_eq hcellA_app)
  have hysnd_iso_heq : HEq y.snd.iso.hom (η.hom.app k.snd.fst ≫ k.snd.iso.hom) :=
    ((congr_arg_heq (fun t => t.iso.hom) hy_snd).trans
      ((heq_of_eq (twoFibreProductLift_app_obj_iso_hom.{u, u + 1, u, u + 1} qY c (pCX ≫ u) sCX cellCcone V k.snd)).trans
        (heq_eqToHom_comp _ _ _))).trans (heq_of_eq hcellC_app)
  have hYA := eq_of_heq_hom (congrArg (qY.app V).toFunctor.obj h_yfst_fst)
    (congrArg (a.app V).toFunctor.obj h_yfst_snd) hyfst_iso_heq
  have hYC := eq_of_heq_hom (congrArg (qY.app V).toFunctor.obj h_ysnd_fst)
    (congrArg (c.app V).toFunctor.obj h_ysnd_snd) hysnd_iso_heq
  have hMid := overlap_iso_cancel ((u.app V).toFunctor ⋙ (qY.app V).toFunctor)
    (qX.app V).toFunctor η k.fst.iso k.snd.iso k.iso
    (congrArg (qY.app V).toFunctor.obj h_yfst_fst)
    (congrArg (qY.app V).toFunctor.obj h_ysnd_fst)
    (congrArg (a.app V).toFunctor.obj h_yfst_snd)
    (congrArg (c.app V).toFunctor.obj h_ysnd_snd)
    y.fst.iso y.snd.iso ((qY.app V).toFunctor.map y.iso.hom) hYA hYC hYX
  exact hL.trans (hMid.trans hR.symm)

end HodgeAtoms.Stack
