module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The strong transformation underlying a morphism of stacks over a base scheme, with explicit
source and target pseudofunctors. -/
def homStrong {S : Scheme.{u}} {X Y : StackOver S}
    (f : StackOver.Hom X Y) :
    X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
  f.left

set_option backward.isDefEq.respectTransparency false in
/-- Composition of base changes of 2-fibre products over a base: for three stacks over a base
with forgetful morphisms to a common base `W` and a further test stack `B`, the composite of the
two base-change morphisms equals the base change of the composite, when the cells are related by
a compatibility triangle. -/
theorem twoFibreProductBaseChange_comp {S : Scheme.{u}}
    {X Y Z W B : StackOver S}
    (qX : StackOver.Hom X W) (qY : StackOver.Hom Y W) (qZ : StackOver.Hom Z W)
    (c : StackOver.Hom B W)
    (u : StackOver.Hom X Y) (v : StackOver.Hom Y Z) (w : StackOver.Hom X Z)
    (θu : @CategoryTheory.Iso (X.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory) (u.left ≫ qY.left) qX.left)
    (θv : @CategoryTheory.Iso (Y.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory) (v.left ≫ qZ.left) qY.left)
    (θw : @CategoryTheory.Iso (X.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory) (w.left ≫ qZ.left) qX.left)
    (t : @CategoryTheory.Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory) (u.left ≫ v.left) w.left)
    (htri : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj V),
      (qZ.left.app V).toFunctor.map ((t.hom.as.app V).toNatTrans.app x) ≫
          (θw.hom.as.app V).toNatTrans.app x =
        (θv.hom.as.app V).toNatTrans.app ((u.left.app V).toFunctor.obj x) ≫
          (θu.hom.as.app V).toNatTrans.app x) :
    Nonempty (@CategoryTheory.Iso
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} qX.left c.left :
          Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}) ⟶
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} qZ.left c.left :
          Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}))
      (Pseudofunctor.StrongTrans.homCategory)
      (((StackOver.twoFibreProductBaseChange qX qY c u θu).left :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} qX.left c.left :
            Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}) ⟶
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} qY.left c.left :
            Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1})) ≫
        ((StackOver.twoFibreProductBaseChange qY qZ c v θv).left :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} qY.left c.left :
            Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}) ⟶
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} qZ.left c.left :
            Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1})))
      ((StackOver.twoFibreProductBaseChange qX qZ c w θw).left :
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} qX.left c.left :
          Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}) ⟶
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} qZ.left c.left :
          Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}))) := by
  let θuS : (homStrong u ≫ homStrong qY) ≅ homStrong qX := θu
  let θvS : (homStrong v ≫ homStrong qZ) ≅ homStrong qY := θv
  let θwS : (homStrong w ≫ homStrong qZ) ≅ homStrong qX := θw
  let tS : (homStrong u ≫ homStrong v) ≅ homStrong w := t
  have htriS : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj V),
      ((homStrong qZ).app V).toFunctor.map ((tS.hom.as.app V).toNatTrans.app x) ≫
          (θwS.hom.as.app V).toNatTrans.app x =
        (θvS.hom.as.app V).toNatTrans.app (((homStrong u).app V).toFunctor.obj x) ≫
          (θuS.hom.as.app V).toNatTrans.app x := by
    intro V x
    exact htri V x
  let KX : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1} :=
    TauCeti.Stack.twoFiberProduct.{u + 1, u} (homStrong qX) (homStrong c)
  let KY : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1} :=
    TauCeti.Stack.twoFiberProduct.{u + 1, u} (homStrong qY) (homStrong c)
  let KZ : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1} :=
    TauCeti.Stack.twoFiberProduct.{u + 1, u} (homStrong qZ) (homStrong c)
  let PX : KX ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (homStrong qX) (homStrong c)
  let QX : KX ⟶ B.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (homStrong qX) (homStrong c)
  let PY : KY ⟶ Y.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (homStrong qY) (homStrong c)
  let QY : KY ⟶ B.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (homStrong qY) (homStrong c)
  let PZ : KZ ⟶ Z.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (homStrong qZ) (homStrong c)
  let QZ : KZ ⟶ B.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (homStrong qZ) (homStrong c)
  let IX : @CategoryTheory.Iso (KX ⟶ W.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory) (PX ≫ homStrong qX) (QX ≫ homStrong c) :=
    TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (homStrong qX) (homStrong c)
  let IY : @CategoryTheory.Iso (KY ⟶ W.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory) (PY ≫ homStrong qY) (QY ≫ homStrong c) :=
    TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (homStrong qY) (homStrong c)
  let IZ : @CategoryTheory.Iso (KZ ⟶ W.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory) (PZ ≫ homStrong qZ) (QZ ≫ homStrong c) :=
    TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (homStrong qZ) (homStrong c)
  let θLu :=
    (α_ PX (homStrong u) (homStrong qY)) ≪≫ Bicategory.whiskerLeftIso PX θuS ≪≫
      HodgeAtoms.Stack.twoFibreProductComm.{u, u + 1} (homStrong qX) (homStrong c)
  let θLv :=
    (α_ PY (homStrong v) (homStrong qZ)) ≪≫ Bicategory.whiskerLeftIso PY θvS ≪≫
      HodgeAtoms.Stack.twoFibreProductComm.{u, u + 1} (homStrong qY) (homStrong c)
  let θLw :=
    (α_ PX (homStrong w) (homStrong qZ)) ≪≫ Bicategory.whiskerLeftIso PX θwS ≪≫
      HodgeAtoms.Stack.twoFibreProductComm.{u, u + 1} (homStrong qX) (homStrong c)
  let m : KX ⟶ KY :=
    twoFibreProductLift.{u, u + 1} (homStrong qY) (homStrong c) (PX ≫ (homStrong u)) QX θLu
  let n : KY ⟶ KZ :=
    twoFibreProductLift.{u, u + 1} (homStrong qZ) (homStrong c) (PY ≫ (homStrong v)) QY θLv
  let l : KX ⟶ KZ :=
    twoFibreProductLift.{u, u + 1} (homStrong qZ) (homStrong c) (PX ≫ (homStrong w)) QX θLw
  let Am : (m ≫ PY) ≅ (PX ≫ (homStrong u)) :=
    twoFibreProductLift_fstIso.{u, u + 1} (homStrong qY) (homStrong c) (PX ≫ (homStrong u)) QX θLu
  let Bm : (m ≫ QY) ≅ QX :=
    twoFibreProductLift_sndIso.{u, u + 1} (homStrong qY) (homStrong c) (PX ≫ (homStrong u)) QX θLu
  let An : (n ≫ PZ) ≅ (PY ≫ (homStrong v)) :=
    twoFibreProductLift_fstIso.{u, u + 1} (homStrong qZ) (homStrong c) (PY ≫ (homStrong v)) QY θLv
  let Bn : (n ≫ QZ) ≅ QY :=
    twoFibreProductLift_sndIso.{u, u + 1} (homStrong qZ) (homStrong c) (PY ≫ (homStrong v)) QY θLv
  let Al : (l ≫ PZ) ≅ (PX ≫ (homStrong w)) :=
    twoFibreProductLift_fstIso.{u, u + 1} (homStrong qZ) (homStrong c) (PX ≫ (homStrong w)) QX θLw
  let Bl : (l ≫ QZ) ≅ QX :=
    twoFibreProductLift_sndIso.{u, u + 1} (homStrong qZ) (homStrong c) (PX ≫ (homStrong w)) QX θLw

  have hm : (StackOver.twoFibreProductBaseChange qX qY c u θuS).left = m := by
    unfold StackOver.twoFibreProductBaseChange
    rw [StackOver.twoFibreProductLiftWithCells_left]
    rfl
  have hn : (StackOver.twoFibreProductBaseChange qY qZ c v θvS).left = n := by
    unfold StackOver.twoFibreProductBaseChange
    rw [StackOver.twoFibreProductLiftWithCells_left]
    rfl
  have hl : (StackOver.twoFibreProductBaseChange qX qZ c w θwS).left = l := by
    unfold StackOver.twoFibreProductBaseChange
    rw [StackOver.twoFibreProductLiftWithCells_left]
    rfl
  apply Nonempty.intro
  rw [hm, hn, hl]
  let R : (m ≫ n) ≫ PZ ≅ PX ≫ (homStrong w) :=
    (α_ m n PZ) ≪≫ Bicategory.whiskerLeftIso m An ≪≫ (α_ m PY (homStrong v)).symm ≪≫
      Bicategory.whiskerRightIso Am (homStrong v) ≪≫ (α_ PX (homStrong u) (homStrong v)) ≪≫
      Bicategory.whiskerLeftIso PX tS
  let S' : (m ≫ n) ≫ QZ ≅ QX :=
    (α_ m n QZ) ≪≫ Bicategory.whiskerLeftIso m Bn ≪≫ Bm
  let e₁ : (m ≫ n) ≫ PZ ≅ l ≫ PZ := R ≪≫ Al.symm
  let e₂ : (m ≫ n) ≫ QZ ≅ l ≫ QZ := S' ≪≫ Bl.symm
  refine TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} (α := (homStrong qZ)) (β := (homStrong c))
    (φ := m ≫ n) (ψ := l) e₁ e₂ ?_
  ext V x

  -- The projection isomorphisms of the lifts have identity components.
  have aM_id : (Am.hom.as.app V).toNatTrans.app x =
      𝟙 (((homStrong u).app V).toFunctor.obj ((PX.app V).toFunctor.obj x)) := by
    dsimp only [Am]
    exact twoFibreProductLift_fstIso_hom_app.{u, u + 1} (homStrong qY) (homStrong c) (PX ≫ (homStrong u)) QX θLu V x
  have bM_id : (Bm.hom.as.app V).toNatTrans.app x =
      𝟙 ((QX.app V).toFunctor.obj x) := by
    dsimp only [Bm]
    exact twoFibreProductLift_sndIso_hom_app.{u, u + 1} (homStrong qY) (homStrong c) (PX ≫ (homStrong u)) QX θLu V x
  have aN_id :
      (An.hom.as.app V).toNatTrans.app ((m.app V).toFunctor.obj x) =
        𝟙 (((homStrong v).app V).toFunctor.obj
          ((PY.app V).toFunctor.obj ((m.app V).toFunctor.obj x))) := by
    dsimp only [An]
    exact twoFibreProductLift_fstIso_hom_app.{u, u + 1} (homStrong qZ) (homStrong c) (PY ≫ (homStrong v)) QY θLv V
      ((m.app V).toFunctor.obj x)
  have bN_id :
      (Bn.hom.as.app V).toNatTrans.app ((m.app V).toFunctor.obj x) =
        𝟙 ((QY.app V).toFunctor.obj ((m.app V).toFunctor.obj x)) := by
    dsimp only [Bn]
    exact twoFibreProductLift_sndIso_hom_app.{u, u + 1} (homStrong qZ) (homStrong c) (PY ≫ (homStrong v)) QY θLv V
      ((m.app V).toFunctor.obj x)
  have aL_id : (Al.hom.as.app V).toNatTrans.app x =
      𝟙 (((homStrong w).app V).toFunctor.obj ((PX.app V).toFunctor.obj x)) := by
    dsimp only [Al]
    exact twoFibreProductLift_fstIso_hom_app.{u, u + 1} (homStrong qZ) (homStrong c) (PX ≫ (homStrong w)) QX θLw V x
  have bL_id : (Bl.hom.as.app V).toNatTrans.app x =
      𝟙 ((QX.app V).toFunctor.obj x) := by
    dsimp only [Bl]
    exact twoFibreProductLift_sndIso_hom_app.{u, u + 1} (homStrong qZ) (homStrong c) (PX ≫ (homStrong w)) QX θLw V x
  have hAli : (Al.inv.as.app V).toNatTrans.app x ≫
      (Al.hom.as.app V).toNatTrans.app x =
      𝟙 (((homStrong w).app V).toFunctor.obj ((PX.app V).toFunctor.obj x)) := by
    have h := congrArg (fun z => (z.as.app V).toNatTrans.app x) Al.inv_hom_id
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app,
      Cat.Hom₂.id_app, Pseudofunctor.StrongTrans.comp_app] at h
    exact h
  have aLi_id : (Al.inv.as.app V).toNatTrans.app x =
      𝟙 (((homStrong w).app V).toFunctor.obj ((PX.app V).toFunctor.obj x)) := by
    have h := hAli
    rw [aL_id] at h
    exact (Category.comp_id _).symm.trans h
  have hBLi : (Bl.inv.as.app V).toNatTrans.app x ≫
      (Bl.hom.as.app V).toNatTrans.app x =
      𝟙 ((QX.app V).toFunctor.obj x) := by
    have h := congrArg (fun z => (z.as.app V).toNatTrans.app x) Bl.inv_hom_id
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app,
      Cat.Hom₂.id_app, Pseudofunctor.StrongTrans.comp_app] at h
    exact h
  have bLi_id : (Bl.inv.as.app V).toNatTrans.app x =
      𝟙 ((QX.app V).toFunctor.obj x) := by
    have h := hBLi
    rw [bL_id] at h
    exact (Category.comp_id _).symm.trans h

  -- Components of the lifted comparison cells.
  have θLu_hom : θLu.hom = (α_ PX (homStrong u) (homStrong qY)).hom ≫
      (Bicategory.whiskerLeftIso PX θuS).hom ≫
      (HodgeAtoms.Stack.twoFibreProductComm.{u, u + 1} (homStrong qX) (homStrong c)).hom := by
    dsimp only [θLu, HodgeAtoms.Stack.twoFibreProductComm]
    repeat rw [Iso.trans_hom]
  have θLv_hom : θLv.hom = (α_ PY (homStrong v) (homStrong qZ)).hom ≫
      (Bicategory.whiskerLeftIso PY θvS).hom ≫
      (HodgeAtoms.Stack.twoFibreProductComm.{u, u + 1} (homStrong qY) (homStrong c)).hom := by
    dsimp only [θLv, HodgeAtoms.Stack.twoFibreProductComm]
    repeat rw [Iso.trans_hom]
  have θLw_hom : θLw.hom = (α_ PX (homStrong w) (homStrong qZ)).hom ≫
      (Bicategory.whiskerLeftIso PX θwS).hom ≫
      (HodgeAtoms.Stack.twoFibreProductComm.{u, u + 1} (homStrong qX) (homStrong c)).hom := by
    dsimp only [θLw, HodgeAtoms.Stack.twoFibreProductComm]
    repeat rw [Iso.trans_hom]
  have θLu_app : (θLu.hom.as.app V).toNatTrans.app x =
      (θuS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) ≫
        (IX.hom.as.app V).toNatTrans.app x := by
    rw [θLu_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    repeat rw [Cat.Hom₂.comp_app]
    rw [Pseudofunctor.StrongTrans.associator_hom_as_app]
    rw [Cat.associator_hom, Cat.Hom₂.id_app]
    simp only [Cat.Hom.comp_obj, Pseudofunctor.StrongTrans.comp_app, Category.id_comp]
    rw [Bicategory.whiskerLeftIso_hom]
    rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    rw [Cat.whiskerLeft_app]
    rfl
  have θLv_app : (θLv.hom.as.app V).toNatTrans.app ((m.app V).toFunctor.obj x) =
      (θvS.hom.as.app V).toNatTrans.app
          ((PY.app V).toFunctor.obj ((m.app V).toFunctor.obj x)) ≫
        (IY.hom.as.app V).toNatTrans.app ((m.app V).toFunctor.obj x) := by
    rw [θLv_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    repeat rw [Cat.Hom₂.comp_app]
    rw [Pseudofunctor.StrongTrans.associator_hom_as_app]
    rw [Cat.associator_hom, Cat.Hom₂.id_app]
    simp only [Cat.Hom.comp_obj, Pseudofunctor.StrongTrans.comp_app, Category.id_comp]
    rw [Bicategory.whiskerLeftIso_hom]
    rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    rw [Cat.whiskerLeft_app]
    rfl
  have θLw_app : (θLw.hom.as.app V).toNatTrans.app x =
      (θwS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) ≫
        (IX.hom.as.app V).toNatTrans.app x := by
    rw [θLw_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    repeat rw [Cat.Hom₂.comp_app]
    rw [Pseudofunctor.StrongTrans.associator_hom_as_app]
    rw [Cat.associator_hom, Cat.Hom₂.id_app]
    simp only [Cat.Hom.comp_obj, Pseudofunctor.StrongTrans.comp_app, Category.id_comp]
    rw [Bicategory.whiskerLeftIso_hom]
    rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    rw [Cat.whiskerLeft_app]
    rfl

  have hY_eq : (IY.hom.as.app V).toNatTrans.app ((m.app V).toFunctor.obj x) =
      (θuS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) ≫
        (IX.hom.as.app V).toNatTrans.app x := by
    dsimp only [IY]
    rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    change (((TauCeti.Stack.twoFiberProduct.liftApp (homStrong qY) (homStrong c)
      (PX ≫ (homStrong u)) QX θLu V).obj x).iso).hom =
        ((θuS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) ≫
          (IX.hom.as.app V).toNatTrans.app x)
    rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
      TauCeti.Stack.twoFiberProduct.liftIso_hom]
    exact θLu_app
  have hZ1_eq : (IZ.hom.as.app V).toNatTrans.app ((l.app V).toFunctor.obj x) =
      (θwS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) ≫
        (IX.hom.as.app V).toNatTrans.app x := by
    dsimp only [IZ]
    rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    change (((TauCeti.Stack.twoFiberProduct.liftApp (homStrong qZ) (homStrong c)
      (PX ≫ (homStrong w)) QX θLw V).obj x).iso).hom =
        ((θwS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) ≫
          (IX.hom.as.app V).toNatTrans.app x)
    rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
      TauCeti.Stack.twoFiberProduct.liftIso_hom]
    exact θLw_app
  have hZ0_eq :
      (IZ.hom.as.app V).toNatTrans.app
          ((n.app V).toFunctor.obj ((m.app V).toFunctor.obj x)) =
        (θvS.hom.as.app V).toNatTrans.app
            (((homStrong u).app V).toFunctor.obj ((PX.app V).toFunctor.obj x)) ≫
          (θuS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) ≫
          (IX.hom.as.app V).toNatTrans.app x := by
    dsimp only [IZ]
    rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    change (((TauCeti.Stack.twoFiberProduct.liftApp (homStrong qZ) (homStrong c)
      (PY ≫ (homStrong v)) QY θLv V).obj ((m.app V).toFunctor.obj x)).iso).hom =
        ((θvS.hom.as.app V).toNatTrans.app
            (((homStrong u).app V).toFunctor.obj ((PX.app V).toFunctor.obj x)) ≫
          (θuS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) ≫
          (IX.hom.as.app V).toNatTrans.app x)
    rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
      TauCeti.Stack.twoFiberProduct.liftIso_hom]
    rw [θLv_app, hY_eq]
    rfl

  have R_hom : R.hom = (α_ m n PZ).hom ≫
      (Bicategory.whiskerLeftIso m An).hom ≫
      (α_ m PY (homStrong v)).inv ≫
      (Bicategory.whiskerRightIso Am (homStrong v)).hom ≫
      (α_ PX (homStrong u) (homStrong v)).hom ≫
      (Bicategory.whiskerLeftIso PX tS).hom := by
    dsimp only [R]
    repeat rw [Iso.trans_hom]
    rw [Iso.symm_hom]
  have S'_hom : S'.hom = (α_ m n QZ).hom ≫
      (Bicategory.whiskerLeftIso m Bn).hom ≫ Bm.hom := by
    dsimp only [S']
    repeat rw [Iso.trans_hom]
  have e₁_hom : e₁.hom = R.hom ≫ Al.inv := by
    dsimp only [e₁]
    rw [Iso.trans_hom, Iso.symm_hom]
  have e₂_hom : e₂.hom = S'.hom ≫ Bl.inv := by
    dsimp only [e₂]
    rw [Iso.trans_hom, Iso.symm_hom]

  have R_app : (R.hom.as.app V).toNatTrans.app x =
      (tS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) := by
    rw [R_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    repeat rw [Cat.Hom₂.comp_app]
    simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app]
    simp only [Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app]
    simp only [Cat.associator_hom, Cat.associator_inv, Cat.Hom₂.id_app]
    rw [aN_id, aM_id]
    have hmap : ((homStrong v).app V).toFunctor.map
        (𝟙 (((homStrong u).app V).toFunctor.obj ((PX.app V).toFunctor.obj x))) =
        𝟙 (((homStrong v).app V).toFunctor.obj
          (((homStrong u).app V).toFunctor.obj ((PX.app V).toFunctor.obj x))) :=
      CategoryTheory.Functor.map_id _ _
    rw [hmap]
    change 𝟙 (((homStrong u ≫ homStrong v).app V).toFunctor.obj
          ((PX.app V).toFunctor.obj x)) ≫
        𝟙 (((homStrong u ≫ homStrong v).app V).toFunctor.obj
          ((PX.app V).toFunctor.obj x)) ≫
        𝟙 (((homStrong u ≫ homStrong v).app V).toFunctor.obj
          ((PX.app V).toFunctor.obj x)) ≫
        𝟙 (((homStrong u ≫ homStrong v).app V).toFunctor.obj
          ((PX.app V).toFunctor.obj x)) ≫
        𝟙 (((homStrong u ≫ homStrong v).app V).toFunctor.obj
          ((PX.app V).toFunctor.obj x)) ≫
        (tS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) =
      (tS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x)
    simp only [Category.id_comp]
  have S'_app : (S'.hom.as.app V).toNatTrans.app x =
      𝟙 ((QX.app V).toFunctor.obj x) := by
    rw [S'_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    repeat rw [Cat.Hom₂.comp_app]
    simp only [Bicategory.whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Cat.whiskerLeft_app]
    simp only [Pseudofunctor.StrongTrans.associator_hom_as_app]
    simp only [Cat.associator_hom, Cat.Hom₂.id_app]
    rw [bN_id, bM_id]
    change 𝟙 ((QX.app V).toFunctor.obj x) ≫
        𝟙 ((QX.app V).toFunctor.obj x) ≫
        𝟙 ((QX.app V).toFunctor.obj x) =
      𝟙 ((QX.app V).toFunctor.obj x)
    simp only [Category.id_comp]
  have e₁_app : (e₁.hom.as.app V).toNatTrans.app x =
      (tS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x) := by
    rw [e₁_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, R_app, aLi_id, Category.comp_id]
    exact Category.comp_id _
  have e₂_app : (e₂.hom.as.app V).toNatTrans.app x =
      𝟙 ((QX.app V).toFunctor.obj x) := by
    rw [e₂_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, S'_app, bLi_id, Category.id_comp]
    exact Category.id_comp _

  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  repeat rw [Cat.Hom₂.comp_app]
  simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.associator_hom, Cat.associator_inv, Cat.Hom₂.id_app]
  simp only [Category.id_comp, Category.comp_id, Cat.Hom.comp_obj,
    Pseudofunctor.StrongTrans.comp_app]
  rw [e₁_app, e₂_app]
  have hcmap : ((homStrong c).app V).toFunctor.map
      (𝟙 ((QX.app V).toFunctor.obj x)) =
      𝟙 (((homStrong c).app V).toFunctor.obj ((QX.app V).toFunctor.obj x)) :=
    CategoryTheory.Functor.map_id _ _
  change ((homStrong qZ).app V).toFunctor.map
        ((tS.hom.as.app V).toNatTrans.app ((PX.app V).toFunctor.obj x)) ≫
        (IZ.hom.as.app V).toNatTrans.app ((l.app V).toFunctor.obj x) =
      (IZ.hom.as.app V).toNatTrans.app
          ((n.app V).toFunctor.obj ((m.app V).toFunctor.obj x)) ≫
        ((homStrong c).app V).toFunctor.map
          (𝟙 ((QX.app V).toFunctor.obj x))
  rw [hcmap]
  rw [hZ1_eq, hZ0_eq]
  rw [← Category.assoc, htriS V ((PX.app V).toFunctor.obj x)]
  exact Eq.trans (Category.assoc _ _ _) (Category.comp_id _).symm

end HodgeAtoms.Stack
