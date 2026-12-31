module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled
public section
set_option autoImplicit false
open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
variable {Q D C L : StackInGroupoids.{0}} {q : StackInGroupoids.Hom Q D}

set_option backward.isDefEq.respectTransparency false in
/-- Loop base change commutes with a pulled piece, over the first projection. -/
theorem bigJFixed_loop_piece {π : StackInGroupoids.Hom C D} {πL : StackInGroupoids.Hom L D}
    (e : Cell(Q,D; I(Q).vcomp q,q)) (l : StackInGroupoids.Hom L C)
    (d : Cell(L,D; πL,l.vcomp π)) :
    let m := pulledCurvePiece q l d
    let c := pulledCurvePiece_over q l d
    let k := pulledCurveBaseMap π I(Q) e
    let k' := pulledCurveBaseMap πL I(Q) e
    let a := (pulledCurveBaseMap_over π I(Q) e).symm
    let a' := (pulledCurveBaseMap_over πL I(Q) e).symm
    ∃ κ : Cell(twoFibreProductStack q πL,twoFibreProductStack q π; m.vcomp k,k'.vcomp m),
      (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) fst(q,π)).symm ≪≫ a) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) m k fst(q,π)).symm) ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ fst(q,π) =
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) fst(q,πL)).symm ≪≫ a') ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k' c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) k' m fst(q,π)).symm := by
  intro m c k k' a a'
  let A := c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) fst(q,π)).symm ≪≫ a) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) m k fst(q,π)).symm
  let B := ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) fst(q,πL)).symm ≪≫ a') ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k' c ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) k' m fst(q,π)).symm
  let u : Cell(twoFibreProductStack q π,C; k.vcomp snd(q,π),snd(q,π)) :=
    twoFibreProductLift_sndIso q π _ _ _
  let v : Cell(twoFibreProductStack q πL,L; k'.vcomp snd(q,πL),snd(q,πL)) :=
    twoFibreProductLift_sndIso q πL _ _ _
  let w : Cell(twoFibreProductStack q πL,C; m.vcomp snd(q,π),snd(q,πL).vcomp l) :=
    twoFibreProductLift_sndIso q π _ _ _
  let T := (Bicategory.associator (B := SchPseudofunctor.{0}) m k snd(q,π) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m u ≪≫ w) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) k' m snd(q,π) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k' w ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) k' snd(q,πL) l).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) v l).symm
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk q π (A.symm ≪≫ B) T ?_,?_⟩
  swap
  · apply Iso.ext
    change A.hom ≫ _ = B.hom
    erw [Bicategory.whiskerRightIso_hom,TauCeti.Stack.twoFiberProduct.isoMk_hom,
      TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_fst]
    exact A.hom_inv_id_assoc _
  · have hfstinv : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : H ⟶ G)
        (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)
        (t : LocallyDiscrete Scheme.{0}ᵒᵖ) (k : K.obj t),
        ((twoFibreProductLift_fstIso f g A B θ).inv.as.app t).toNatTrans.app k = 𝟙 _ := by
      intro F G H K f g A B θ t k
      have h := congrArg (fun m => (m.as.app t).toNatTrans.app k)
        (twoFibreProductLift_fstIso f g A B θ).hom_inv_id
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        twoFibreProductLift_fstIso_hom_app, CategoryTheory.Category.id_comp] at h
      exact h
    have hsndinv : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : H ⟶ G)
        (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)
        (t : LocallyDiscrete Scheme.{0}ᵒᵖ) (k : K.obj t),
        ((twoFibreProductLift_sndIso f g A B θ).inv.as.app t).toNatTrans.app k = 𝟙 _ := by
      intro F G H K f g A B θ t k
      have h := congrArg (fun m => (m.as.app t).toNatTrans.app k)
        (twoFibreProductLift_sndIso f g A B θ).hom_inv_id
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        twoFibreProductLift_sndIso_hom_app, CategoryTheory.Category.id_comp] at h
      exact h
    ext t x
    simp only [A, B, T, a, a', u, v, w, c, pulledCurveBaseMap_over, pulledCurvePiece_over,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv,
      Pseudofunctor.StrongTrans.rightUnitor_inv_as_app, Cat.rightUnitor_inv_app,
      Pseudofunctor.StrongTrans.rightUnitor_hom_as_app, Cat.rightUnitor_hom_app,
      twoFibreProductLift_fstIso_hom_app, twoFibreProductLift_sndIso_hom_app, hfstinv, hsndinv,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_inv_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    simp
    repeat first | erw [CategoryTheory.Functor.map_id] | erw [Category.id_comp] | erw [Category.comp_id]
    let E := (e.hom.as.app t).toNatTrans.app ((fst(q,πL).app t).toFunctor.obj x)
    let H := (d.hom.as.app t).toNatTrans.app ((snd(q,πL).app t).toFunctor.obj x)
    change (𝟙 _ ≫ E ≫ x.iso.hom) ≫ H ≫ 𝟙 _ = 𝟙 _ ≫ E ≫ x.iso.hom ≫ H ≫ 𝟙 _
    repeat first | erw [Category.id_comp] | erw [Category.comp_id] | erw [Category.assoc]

end HodgeAtoms.Stack
