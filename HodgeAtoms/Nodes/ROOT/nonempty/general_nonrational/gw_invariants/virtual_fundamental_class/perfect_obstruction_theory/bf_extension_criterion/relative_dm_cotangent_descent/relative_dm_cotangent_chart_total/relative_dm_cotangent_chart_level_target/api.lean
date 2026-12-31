module

public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Second-factor base change of a representable étale map into a 2-fibre product:
if `ach : U -> X x_S V` is representable etale with `ach` followed by the second
projection of `X x_S V` isomorphic to `g`, and `X` and `V'` have groupoid fibres, then
the canonical lift of (the first projection of `U x_{V'} V'` followed by `ach` followed
by the first projection of `X x_S V`, the second projection of `U x_{V'} V'`) with the
cell pasted from the cell of `X x_S V`, the comparison of `ach` with `g`, and the cell
of `U x_{V'} V'` is representable etale. -/
theorem cechLevelLift_repEtale {X S V V' U : SchPseudofunctor.{u}}
    {f : X ⟶ S} {v : V ⟶ S} {g : U ⟶ V} (π' : V' ⟶ V)
    (ach : U ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f v)
    (hach : IsRepresentableWith (HoldsViaSome @Etale) ach)
    (hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ g)
    (hX : IsGroupoidValued X) (hV' : IsGroupoidValued V') :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp v)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π')
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π')
            (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f) ≪≫
          Bicategory.whiskerLeftIso _
            ((α_ _ _ _) ≪≫
              Bicategory.whiskerLeftIso _
                (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v)) ≪≫
          Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg v) ≪≫
          (α_ _ _ _).symm ≪≫
          Bicategory.whiskerRightIso
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π') v ≪≫
          (α_ _ _ _))) := by
  let liftM : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp v) _ _
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π')
          (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f) ≪≫
        Bicategory.whiskerLeftIso _
          ((α_ _ _ _) ≪≫
            Bicategory.whiskerLeftIso _
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v)) ≪≫
        Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg v) ≪≫
        (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π') v ≪≫
        (α_ _ _ _))
  let liftP : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f v) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v _ _
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp v) ≪≫ (α_ _ _ _).symm)
  let ePhiFst : (liftM ≫ liftP) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v ≅
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v :=
    (α_ _ _ _) ≪≫
      Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f v _ _ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp v) _ _ _ ≪≫
      (α_ _ _ _).symm
  let ePhiSnd : (liftM ≫ liftP) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v :=
    (α_ _ _ _) ≪≫
      Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f v _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp v) _ _ _) π' ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π').symm ≪≫
      Bicategory.whiskerLeftIso _ hg.symm ≪≫
      (α_ _ _ _).symm
  have ePhiFst_hom_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b),
      ((ePhiFst.hom.as.app b).toNatTrans.app k =
        𝟙 (((ach.app b).toFunctor.obj k.fst).fst)) := by
    intro b k
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
      𝟙 (((ach.app b).toFunctor.obj k.fst).fst)
    simp only [Category.id_comp, Category.comp_id]
  have liftP_obj_iso_hom : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).obj b),
      (((liftP.app b).toFunctor.obj y).iso.hom = y.iso.hom) := by
    intro b y
    change (y.iso.hom ≫ 𝟙 _) = y.iso.hom
    simp only [Category.comp_id]
  have liftM_obj_iso_hom : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b),
      (((liftM.app b).toFunctor.obj k).iso.hom =
        ((ach.app b).toFunctor.obj k.fst).iso.hom ≫
          ((v.app b).toFunctor.map ((hg.hom.as.app b).toNatTrans.app k.fst ≫
            k.iso.hom))) := by
    intro b k
    have hwl : ∀ {C D E : Cat.{u, u + 1}} (F : C ⟶ D) {G H : D ⟶ E} (η : G ⟶ H) (X : C),
        (F ◁ η).toNatTrans.app X = η.toNatTrans.app (F.toFunctor.obj X) := by
      intro C D E F G H η X
      exact CategoryTheory.Cat.whiskerLeft_app F η X
    have hwr : ∀ {C D E : Cat.{u, u + 1}} {F G : C ⟶ D} (η : F ⟶ G) (H : D ⟶ E) (X : C),
        (η ▷ H).toNatTrans.app X = H.toFunctor.map (η.toNatTrans.app X) := by
      intro C D E F G η H X
      exact CategoryTheory.Cat.whiskerRight_app H η X
    simp only [liftM, TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
      TauCeti.Stack.twoFiberProduct.liftIso_hom, Iso.trans_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app, Category.assoc,
      Category.id_comp, Category.comp_id, ← Functor.map_comp]
    repeat erw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
    repeat erw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso]
    repeat erw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
    repeat erw [hwl, hwr, CategoryTheory.Cat.Hom₂.comp_app,
      CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.associator_inv_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    simp [← Functor.map_comp] <;> try rfl
  have ePhiSnd_hom_app2 : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b),
      HEq (((ePhiSnd.hom.as.app b).toNatTrans.app k))
        (k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst) := by
    intro b k
    change HEq (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ ((π'.app b).toFunctor.map (𝟙 _)) ≫ k.iso.inv ≫
        (hg.inv.as.app b).toNatTrans.app k.fst ≫ 𝟙 _)
      (k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst)
    simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
    exact HEq.rfl
  have ePhiW : ∀ {B : Type (u + 2)} [Bicategory B] {P Q X S V V' U P2 : B}
      {m : P ⟶ P2} {p : P2 ⟶ Q} {F1 : P ⟶ U} {ach : U ⟶ Q} {sndP : P ⟶ V'}
      {g1 : U ⟶ V} {fstQ : Q ⟶ X} {sndQ : Q ⟶ V} {f : X ⟶ S} {v : V ⟶ S}
      {fstP2 : P2 ⟶ X} {sndP2 : P2 ⟶ V'} {π' : V' ⟶ V}
      {isoQ : fstQ ≫ f ≅ sndQ ≫ v} {isoP2 : fstP2 ≫ f ≅ sndP2 ≫ (π' ≫ v)}
      {isoP : F1 ≫ g1 ≅ sndP ≫ π'} {hg2 : ach ≫ sndQ ≅ g1}
      {liftCompFstP : p ≫ fstQ ≅ fstP2} {liftCompSndP : p ≫ sndQ ≅ sndP2 ≫ π'}
      {liftCompFstM : m ≫ fstP2 ≅ F1 ≫ (ach ≫ fstQ)}
      {liftCompSndM : m ≫ sndP2 ≅ sndP}
      (hm : m ◁ isoP2.hom =
        (α_ m fstP2 f).inv ≫ liftCompFstM.hom ▷ f ≫
          ((α_ F1 (ach ≫ fstQ) f) ≪≫
            Bicategory.whiskerLeftIso F1
              ((α_ ach fstQ f) ≪≫ Bicategory.whiskerLeftIso ach isoQ) ≪≫
            Bicategory.whiskerLeftIso F1 (α_ ach sndQ v).symm ≪≫
            Bicategory.whiskerLeftIso F1 (Bicategory.whiskerRightIso hg2 v) ≪≫
            (α_ F1 g1 v).symm ≪≫ Bicategory.whiskerRightIso isoP v ≪≫
            (α_ sndP π' v)).hom ≫
          liftCompSndM.inv ▷ (π' ≫ v) ≫ (α_ m sndP2 (π' ≫ v)).hom)
      (hp : p ◁ isoQ.hom =
        (α_ p fstQ f).inv ≫ liftCompFstP.hom ▷ f ≫
          (isoP2 ≪≫ (α_ sndP2 π' v).symm).hom ≫ liftCompSndP.inv ▷ v ≫
          (α_ p sndQ v).hom),
      HEq (((α_ m p fstQ) ≪≫ Bicategory.whiskerLeftIso m liftCompFstP ≪≫
            liftCompFstM ≪≫ (α_ F1 ach fstQ).symm).hom ▷ f ≫
          (α_ (F1 ≫ ach) fstQ f).hom ≫ (F1 ≫ ach) ◁ isoQ.hom ≫
          (α_ (F1 ≫ ach) sndQ v).inv)
        ((α_ (m ≫ p) fstQ f).hom ≫ (m ≫ p) ◁ isoQ.hom ≫
          (α_ (m ≫ p) sndQ v).inv ≫
          ((α_ m p sndQ) ≪≫ Bicategory.whiskerLeftIso m liftCompSndP ≪≫
            (α_ m sndP2 π').symm ≪≫ Bicategory.whiskerRightIso liftCompSndM π' ≪≫
            isoP.symm ≪≫ Bicategory.whiskerLeftIso F1 hg2.symm ≪≫
            (α_ F1 ach sndQ).symm).hom ▷ v) := by
    intro B _ P Q X S V V' U P2 m p F1 ach sndP g1 fstQ sndQ f v fstP2 sndP2 π'
      isoQ isoP2 isoP hg2 liftCompFstP liftCompSndP liftCompFstM liftCompSndM hm hp
    apply heq_of_eq
    simp only [Bicategory.comp_whiskerLeft]
    rw [hp]
    simp only [Bicategory.whiskerLeft_comp, Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv]
    rw [hm]
    simp only [Bicategory.whiskerLeft_comp, Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv]
    bicategory
    simp only [Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_inv, Category.id_comp, Category.comp_id]
    simp
  let ePhi : liftM ≫ liftP ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f v ePhiFst ePhiSnd
      (eq_of_heq (ePhiW (P := TauCeti.Stack.twoFiberProduct.{u + 1, u} g π')
        (Q := TauCeti.Stack.twoFiberProduct.{u + 1, u} f v) (X := X) (S := S)
        (V := V) (V' := V') (U := U)
        (P2 := TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v))
        (m := liftM) (p := liftP)
        (F1 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') (ach := ach)
        (sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π') (g1 := g)
        (fstQ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
        (sndQ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v)
        (f := f) (v := v)
        (fstP2 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp v))
        (sndP2 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp v))
        (π' := π')
        (isoQ := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v)
        (isoP2 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp v))
        (isoP := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π') (hg2 := hg)
        (liftCompFstP := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f v _ _ _)
        (liftCompSndP := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f v _ _ _)
        (liftCompFstM := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
          f (π'.vcomp v) _ _ _)
        (liftCompSndM := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
          f (π'.vcomp v) _ _ _)
        (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} f (π'.vcomp v)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π' ≫ ach ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g π')
          ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π')
              (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f) ≪≫
            Bicategory.whiskerLeftIso _
              ((α_ _ _ _) ≪≫
                Bicategory.whiskerLeftIso _
                  (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v)) ≪≫
            Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
            Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg v) ≪≫
            (α_ _ _ _).symm ≪≫
            Bicategory.whiskerRightIso
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g π') v ≪≫
            (α_ _ _ _)))
        (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} f v
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp v))
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp v) ≫ π')
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp v) ≪≫
            (α_ _ _ _).symm))))
  let phiLift : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} liftP ach) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftP ach liftM
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ePhi
  have phiLift_map_snd : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b} (φ : k ⟶ k'),
      (((phiLift.app b).toFunctor.map φ).snd = φ.fst) := by
    intro b k k' φ
    rfl
  have phiLift_map_fst_snd : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b} (φ : k ⟶ k'),
      (((phiLift.app b).toFunctor.map φ).fst.snd = φ.snd) := by
    intro b k k' φ
    rfl
  have phiLift_map_fst_fst : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b} (φ : k ⟶ k'),
      (((phiLift.app b).toFunctor.map φ).fst.fst =
        ((ach.app b).toFunctor.map φ.fst).fst) := by
    intro b k k' φ
    rfl
  have liftP_map_fst : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {y w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).obj b}
      (φ : y ⟶ w),
      (((liftP.app b).toFunctor.map φ).fst = φ.fst) := by
    intro b y w φ
    rfl
  have liftP_map_snd : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {y w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)).obj b}
      (φ : y ⟶ w),
      (((liftP.app b).toFunctor.map φ).snd =
        (π'.app b).toFunctor.map φ.snd) := by
    intro b y w φ
    rfl
  have phiLift_obj_iso_hom_fst : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b),
      (((phiLift.app b).toFunctor.obj k).iso.hom.fst =
        𝟙 (((ach.app b).toFunctor.obj k.fst).fst)) := by
    intro b k
    exact ePhiFst_hom_app b k
  have phiLift_obj_iso_hom_snd : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b),
      HEq (((phiLift).app b).toFunctor.obj k).iso.hom.snd
        (k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst) := by
    intro b k
    exact ePhiSnd_hom_app2 b k
  have hgcomp_inv_hom_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : U.obj b),
      (hg.inv.as.app b).toNatTrans.app z ≫ (hg.hom.as.app b).toNatTrans.app z = 𝟙 _ := by
    intro b z
    exact congrArg (fun m => (m.as.app b).toNatTrans.app z) hg.inv_hom_id
  have hgcomp_hom_inv_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : U.obj b),
      (hg.hom.as.app b).toNatTrans.app z ≫ (hg.inv.as.app b).toNatTrans.app z = 𝟙 _ := by
    intro b z
    exact congrArg (fun m => (m.as.app b).toNatTrans.app z) hg.hom_inv_id
  have phiLift_app_faithful : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ),
      ((phiLift.app b).toFunctor.Faithful) := by
    intro b
    refine ⟨?_⟩
    intro k k' φ₁ φ₂ h
    apply CategoricalPullback.hom_ext
    · have h2 := congrArg CategoricalPullback.Hom.snd h
      rw [phiLift_map_snd b, phiLift_map_snd b] at h2
      exact h2
    · have h2 := congrArg (fun θ => θ.fst.snd) h
      rw [phiLift_map_fst_snd b, phiLift_map_fst_snd b] at h2
      exact h2
  have phiLift_app_full : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ),
      ((phiLift.app b).toFunctor.Full) := by
    intro b
    have hgcomp_inv_hom : ∀ z : U.obj b,
        (hg.inv.as.app b).toNatTrans.app z ≫ (hg.hom.as.app b).toNatTrans.app z = 𝟙 _ := by
      intro z
      exact congrArg (fun m => (m.as.app b).toNatTrans.app z) hg.inv_hom_id
    have hgcomp_inv_hom_assoc : ∀ (z : U.obj b) {W : V.obj b}
        (t : (g.app b).toFunctor.obj z ⟶ W),
        (hg.inv.as.app b).toNatTrans.app z ≫ ((hg.hom.as.app b).toNatTrans.app z ≫ t) =
          t := by
      intro z W t
      rw [← Category.assoc, hgcomp_inv_hom, Category.id_comp]
    refine ⟨?_⟩
    intro k k' σ
    refine ⟨{ fst := σ.snd
              snd := σ.fst.snd
              w := ?_ }, ?_⟩
    · show (g.app b).toFunctor.map σ.snd ≫ k'.iso.hom =
        k.iso.hom ≫ (π'.app b).toFunctor.map σ.fst.snd
      have hnat : ((ach.app b).toFunctor.map σ.snd).snd ≫
            (hg.hom.as.app b).toNatTrans.app k'.fst =
          (hg.hom.as.app b).toNatTrans.app k.fst ≫ (g.app b).toFunctor.map σ.snd := by
        exact (hg.hom.as.app b).toNatTrans.naturality σ.snd
      have h2 : (π'.app b).toFunctor.map σ.fst.snd ≫
            (k'.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k'.fst) =
          (k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst) ≫
            ((ach.app b).toFunctor.map σ.snd).snd := by
        have h := congrArg CategoricalPullback.Hom.snd σ.w
        simp only [TauCeti.Stack.twoFiberProduct.comp_snd'] at h
        rw [liftP_map_snd b, eq_of_heq (phiLift_obj_iso_hom_snd b k'),
          eq_of_heq (phiLift_obj_iso_hom_snd b k)] at h
        exact h
      have h3 : (π'.app b).toFunctor.map σ.fst.snd ≫ k'.iso.inv =
          k.iso.inv ≫ (g.app b).toFunctor.map σ.snd := by
        calc (π'.app b).toFunctor.map σ.fst.snd ≫ k'.iso.inv
            = ((π'.app b).toFunctor.map σ.fst.snd ≫
                (k'.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k'.fst)) ≫
              (hg.hom.as.app b).toNatTrans.app k'.fst := by
              simp [Category.assoc, hgcomp_inv_hom]
          _ = ((k.iso.inv ≫ (hg.inv.as.app b).toNatTrans.app k.fst) ≫
                ((ach.app b).toFunctor.map σ.snd).snd) ≫
              (hg.hom.as.app b).toNatTrans.app k'.fst := by rw [h2]
          _ = k.iso.inv ≫ (g.app b).toFunctor.map σ.snd := by
              simp [Category.assoc, hnat, hgcomp_inv_hom_assoc]
      have h5 : k.iso.hom ≫ (π'.app b).toFunctor.map σ.fst.snd =
          (g.app b).toFunctor.map σ.snd ≫ k'.iso.hom := by
        calc k.iso.hom ≫ (π'.app b).toFunctor.map σ.fst.snd
            = k.iso.hom ≫ ((π'.app b).toFunctor.map σ.fst.snd ≫ k'.iso.inv) ≫
                k'.iso.hom := by simp [Category.assoc]
          _ = k.iso.hom ≫ (k.iso.inv ≫
                (g.app b).toFunctor.map σ.snd) ≫ k'.iso.hom := by
              rw [show (π'.app b).toFunctor.map σ.fst.snd ≫ k'.iso.inv =
                k.iso.inv ≫ (g.app b).toFunctor.map σ.snd from h3]
          _ = (g.app b).toFunctor.map σ.snd ≫ k'.iso.hom := by
              simp [Category.assoc]
      exact h5.symm
    · have hwf : σ.fst.fst = ((ach.app b).toFunctor.map σ.snd).fst := by
        have h := congrArg CategoricalPullback.Hom.fst σ.w
        simp only [TauCeti.Stack.twoFiberProduct.comp_fst'] at h
        rw [liftP_map_fst b, phiLift_obj_iso_hom_fst b k',
          phiLift_obj_iso_hom_fst b k] at h
        erw [Category.comp_id, Category.id_comp] at h
        exact h
      apply CategoricalPullback.hom_ext
      · apply CategoricalPullback.hom_ext
        · rw [phiLift_map_fst_fst b]; exact hwf.symm
        · rw [phiLift_map_fst_snd b]
      · rw [phiLift_map_snd b]
  have phiLift_app_essSurj : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ),
      ((phiLift.app b).toFunctor.EssSurj) := by
    intro b
    refine ⟨?_⟩
    intro y
    let e : (g.app b).toFunctor.obj y.snd ≅ (π'.app b).toFunctor.obj y.fst.snd :=
      { hom := (hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd
        inv := y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd
        hom_inv_id := by
          have h1 : y.iso.inv.snd ≫ y.iso.hom.snd = 𝟙 _ := by
            erw [← TauCeti.Stack.twoFiberProduct.comp_snd', Iso.inv_hom_id]
            simp only [TauCeti.Stack.twoFiberProduct.id_snd']
          have h1' : ∀ {W : V.obj b}
              (t : ((ach.app b).toFunctor.obj y.snd).snd ⟶ W),
              y.iso.inv.snd ≫ (y.iso.hom.snd ≫ t) = t := by
            intro W t
            simp only [← Category.assoc, h1, Category.id_comp]
          calc ((hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd) ≫
                (y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd)
              = (hg.inv.as.app b).toNatTrans.app y.snd ≫
                (y.iso.inv.snd ≫ (y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd)) :=
                Category.assoc _ _ _
            _ = (hg.inv.as.app b).toNatTrans.app y.snd ≫
                (hg.hom.as.app b).toNatTrans.app y.snd :=
                congrArg _ (h1' _)
            _ = 𝟙 _ := hgcomp_inv_hom_app b y.snd
        inv_hom_id := by
          have h2 : y.iso.hom.snd ≫ y.iso.inv.snd =
              𝟙 ((π'.app b).toFunctor.obj y.fst.snd) := by
            have h2' : y.iso.hom.snd ≫ y.iso.inv.snd =
                𝟙 (((liftP.app b).toFunctor.obj y.fst).snd) := by
              erw [← TauCeti.Stack.twoFiberProduct.comp_snd', Iso.hom_inv_id]
              simp only [TauCeti.Stack.twoFiberProduct.id_snd']
            exact h2'
          calc (y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd) ≫
                ((hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd)
              = y.iso.hom.snd ≫ ((hg.hom.as.app b).toNatTrans.app y.snd ≫
                ((hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd)) :=
                Category.assoc _ _ _
            _ = y.iso.hom.snd ≫ y.iso.inv.snd := by
                congr 1
                exact (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ y.iso.inv.snd) (hgcomp_hom_inv_app b y.snd)).trans
                    (Category.id_comp _))
            _ = 𝟙 _ := h2 }
    let k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g π').obj b :=
      ⟨y.snd, y.fst.snd, e⟩
    let e1a : ((liftM.app b).toFunctor.obj k).fst ≅ y.fst.fst :=
      { hom := y.iso.inv.fst
        inv := y.iso.hom.fst
        hom_inv_id := by
          have h1 : y.iso.inv.fst ≫ y.iso.hom.fst =
              𝟙 (((ach.app b).toFunctor.obj y.snd).fst) := by
            erw [← TauCeti.Stack.twoFiberProduct.comp_fst', Iso.inv_hom_id]
            simp only [TauCeti.Stack.twoFiberProduct.id_fst']
          exact h1
        inv_hom_id := by
          have h2 : y.iso.hom.fst ≫ y.iso.inv.fst = 𝟙 y.fst.fst := by
            have h2' : y.iso.hom.fst ≫ y.iso.inv.fst =
                𝟙 (((liftP.app b).toFunctor.obj y.fst).fst) := by
              erw [← TauCeti.Stack.twoFiberProduct.comp_fst', Iso.hom_inv_id]
              simp only [TauCeti.Stack.twoFiberProduct.id_fst']
            exact h2'
          exact h2 }
    have hcomp : (hg.hom.as.app b).toNatTrans.app k.fst ≫ k.iso.hom = y.iso.inv.snd := by
      show (hg.hom.as.app b).toNatTrans.app y.snd ≫
        ((hg.inv.as.app b).toNatTrans.app y.snd ≫ y.iso.inv.snd) = y.iso.inv.snd
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ y.iso.inv.snd) (hgcomp_hom_inv_app b y.snd)).trans
          (Category.id_comp _))
    have w1 : (f.app b).toFunctor.map y.iso.inv.fst ≫ y.fst.iso.hom =
        (((liftM.app b).toFunctor.obj k).iso.hom ≫
          ((π'.vcomp v).app b).toFunctor.map (𝟙 y.fst.snd)) := by
      rw [liftM_obj_iso_hom b k]
      erw [hcomp]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rw [← liftP_obj_iso_hom b y.fst]
      exact y.iso.inv.w
    let e1 : ((phiLift.app b).toFunctor.obj k).fst ≅ y.fst :=
      CategoricalPullback.mkIso e1a (Iso.refl _) w1
    have wout : ((liftP.app b).toFunctor.map e1.hom ≫ y.iso.hom =
        (((phiLift.app b).toFunctor.obj k).iso.hom ≫
          (ach.app b).toFunctor.map (𝟙 y.snd))) := by
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      apply CategoricalPullback.hom_ext
      · rw [TauCeti.Stack.twoFiberProduct.comp_fst', liftP_map_fst b,
          phiLift_obj_iso_hom_fst b k]
        show y.iso.inv.fst ≫ y.iso.hom.fst = 𝟙 _
        simp only [← TauCeti.Stack.twoFiberProduct.comp_fst', Iso.inv_hom_id,
          TauCeti.Stack.twoFiberProduct.id_fst']
      · rw [TauCeti.Stack.twoFiberProduct.comp_snd', liftP_map_snd b,
          eq_of_heq (phiLift_obj_iso_hom_snd b k)]
        show (π'.app b).toFunctor.map (𝟙 y.fst.snd) ≫ y.iso.hom.snd =
          (y.iso.hom.snd ≫ (hg.hom.as.app b).toNatTrans.app y.snd) ≫
            (hg.inv.as.app b).toNatTrans.app y.snd
        erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
          hgcomp_hom_inv_app b, Category.comp_id]
    exact ⟨k, ⟨CategoricalPullback.mkIso e1 (Iso.refl _) wout⟩⟩
  have hP2 : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp v)) := by
    intro T
    haveI := hX T
    haveI := hV' T
    infer_instance
  have hRepFst : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftP ach) :=
    isRepresentableEtale_twoFiberProduct_fst hach hP2 liftP
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (phiLift.app b).toFunctor.IsEquivalence :=
    fun b => ⟨phiLift_app_faithful b, phiLift_app_full b, phiLift_app_essSurj b⟩
  have hRepComp : IsRepresentableWith (HoldsViaSome @Etale) (phiLift.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftP ach)) := by
    have h := hRepFst.comp_equivalence phiLift.equivalenceOfIsEquivalence
    rwa [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
  have hRepM : IsRepresentableWith (HoldsViaSome @Etale) liftM :=
    isRepresentableWith_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} liftP ach liftM
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g π') ePhi) hRepComp
  exact hRepM

end HodgeAtoms.Stack
