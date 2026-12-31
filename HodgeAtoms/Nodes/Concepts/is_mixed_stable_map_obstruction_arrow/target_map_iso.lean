module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

universe u

/-- Over an arbitrary base scheme `B`, two morphisms `p₀₁, p₀₂` from `stableMapSlicePseudofunctor`
to `prestableCurveStack n B` that both factor `forgetfulMorphism Y.hom n` through
`markedCurveStackLiftToFamilies n B` are isomorphic by an isomorphism `ep0 : p₀₁ ≅ p₀₂`
intertwining the two comparison 2-isomorphisms `mp₁` and `mp₂` pointwise. -/
theorem exists_iso_p0_of_mp_over {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    (p₀₁ p₀₂ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n) :
    ∃ ep0 : p₀₁ ≅ p₀₂,
      ∀ (T : Scheme.{0}) (g : T ⟶ B)
        (ξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩),
        ((markedCurveStackLiftToFamilies n B).app ⟨op (Over.mk g)⟩).toFunctor.map
            (ULift.up ((ep0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ)) ≫
          (mp₂.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ =
        (mp₁.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ := by
  let L := markedCurveStackLiftToFamilies n B
  let hfull := markedCurveStackLiftToFamilies_full n B
  let hfaith := markedCurveStackLiftToFamilies_faithful n B
  let e : liftStrongTrans.{1} p₀₁ ≫ L ≅ liftStrongTrans.{1} p₀₂ ≫ L := mp₁ ≪≫ mp₂.symm
  let appLift (a : LocallyDiscrete (Over B)ᵒᵖ) :
      (liftStrongTrans.{1} p₀₁).app a ≅ (liftStrongTrans.{1} p₀₂).app a := by
    have := hfull a
    have := hfaith a
    let appObj (ξ : ((stableMapSlicePseudofunctor Y.hom n).comp catULift.{1}).obj a) :
        ((liftStrongTrans.{1} p₀₁).app a).toFunctor.obj ξ ≅
          ((liftStrongTrans.{1} p₀₂).app a).toFunctor.obj ξ :=
      { hom := (L.app a).toFunctor.preimage ((e.hom.as.app a).toNatTrans.app ξ)
        inv := (L.app a).toFunctor.preimage ((e.inv.as.app a).toNatTrans.app ξ)
        hom_inv_id := (L.app a).toFunctor.map_injective (by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
            CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
          exact congrArg (fun t => (t.as.app a).toNatTrans.app ξ) e.hom_inv_id)
        inv_hom_id := (L.app a).toFunctor.map_injective (by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
            CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
          exact congrArg (fun t => (t.as.app a).toNatTrans.app ξ) e.inv_hom_id) }
    refine Cat.Hom.isoMk (NatIso.ofComponents appObj (fun {ξ₁ ξ₂} φ =>
      (L.app a).toFunctor.map_injective (by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        change (L.app a).toFunctor.map _ ≫ (L.app a).toFunctor.map ((L.app a).toFunctor.preimage _) =
          (L.app a).toFunctor.map ((L.app a).toFunctor.preimage _) ≫ (L.app a).toFunctor.map _
        rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]
        exact (e.hom.as.app a).toNatTrans.naturality φ)))
  have hmap (a : LocallyDiscrete (Over B)ᵒᵖ)
      (ξ : ((stableMapSlicePseudofunctor Y.hom n).comp catULift.{1}).obj a) :
      (L.app a).toFunctor.map ((appLift a).hom.toNatTrans.app ξ) =
        (e.hom.as.app a).toNatTrans.app ξ := by
    have := hfull a
    exact CategoryTheory.Functor.map_preimage (L.app a).toFunctor ((e.hom.as.app a).toNatTrans.app ξ)
  let appDown (a : LocallyDiscrete (Over B)ᵒᵖ) : p₀₁.app a ≅ p₀₂.app a :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun ξ =>
        { hom := ((appLift a).hom.toNatTrans.app (ULiftHom.objUp.{1, 0} ξ)).down
          inv := ((appLift a).inv.toNatTrans.app (ULiftHom.objUp.{1, 0} ξ)).down
          hom_inv_id := congrArg ULift.down
            (congrArg (fun t => t.toNatTrans.app (ULiftHom.objUp.{1, 0} ξ)) (appLift a).hom_inv_id)
          inv_hom_id := congrArg ULift.down
            (congrArg (fun t => t.toNatTrans.app (ULiftHom.objUp.{1, 0} ξ)) (appLift a).inv_hom_id) })
      (fun {ξ₁ ξ₂} φ => congrArg ULift.down
        ((appLift a).hom.toNatTrans.naturality (ULift.up φ))))
  let ep0 : p₀₁ ≅ p₀₂ := Pseudofunctor.StrongTrans.isoMk appDown (fun {a b} f => by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext ξ
    have := hfaith b
    let ξ' : ((stableMapSlicePseudofunctor Y.hom n).comp catULift.{1}).obj a :=
      ULiftHom.objUp.{1, 0} ξ
    apply congrArg ULift.down
    apply (L.app b).toFunctor.map_injective
    have hnat := congrArg (fun t : Cat.Hom₂ _ _ => t.toNatTrans.app ξ') (e.hom.as.naturality f)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
    have hl : ∀ (k : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B),
        ((liftStrongTrans.{1} k).naturality f).hom.toNatTrans.app ξ' =
          ULift.up ((k.naturality f).hom.toNatTrans.app ξ) := fun k => by
      apply ULift.ext
      change 𝟙 _ ≫ (k.naturality f).hom.toNatTrans.app ξ ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    have hLcomp :
        (L.app b).toFunctor.map (ULift.up (((appDown b).hom.toNatTrans.app
              (((stableMapSlicePseudofunctor Y.hom n).map f).toFunctor.obj ξ)) ≫
            (p₀₂.naturality f).hom.toNatTrans.app ξ)) =
          (e.hom.as.app b).toNatTrans.app
              ((((stableMapSlicePseudofunctor Y.hom n).comp catULift.{1}).map f).toFunctor.obj ξ') ≫
            (L.app b).toFunctor.map (((liftStrongTrans.{1} p₀₂).naturality f).hom.toNatTrans.app ξ') := by
      rw [hl p₀₂]
      have harg : (ULift.up (((appDown b).hom.toNatTrans.app
              (((stableMapSlicePseudofunctor Y.hom n).map f).toFunctor.obj ξ)) ≫
            (p₀₂.naturality f).hom.toNatTrans.app ξ) :
          ((liftStrongTrans.{1} p₀₁).app b).toFunctor.obj
              ((((stableMapSlicePseudofunctor Y.hom n).comp catULift.{1}).map f).toFunctor.obj ξ') ⟶ _) =
        (appLift b).hom.toNatTrans.app
              ((((stableMapSlicePseudofunctor Y.hom n).comp catULift.{1}).map f).toFunctor.obj ξ') ≫
          ULift.up ((p₀₂.naturality f).hom.toNatTrans.app ξ) := rfl
      rw [harg, CategoryTheory.Functor.map_comp, hmap b]
    have hRcomp :
        (L.app b).toFunctor.map (ULift.up ((p₀₁.naturality f).hom.toNatTrans.app ξ ≫
            ((prestableCurveStack n B).map f).toFunctor.map
              ((appDown a).hom.toNatTrans.app ξ))) =
          (L.app b).toFunctor.map (((liftStrongTrans.{1} p₀₁).naturality f).hom.toNatTrans.app ξ') ≫
            (L.app b).toFunctor.map
              ((((prestableCurveStack n B).comp catULift.{1}).map f).toFunctor.map
                ((appLift a).hom.toNatTrans.app ξ')) := by
      rw [hl p₀₁]
      have harg : (ULift.up ((p₀₁.naturality f).hom.toNatTrans.app ξ ≫
            ((prestableCurveStack n B).map f).toFunctor.map
              ((appDown a).hom.toNatTrans.app ξ)) :
          ((liftStrongTrans.{1} p₀₁).app b).toFunctor.obj
              ((((stableMapSlicePseudofunctor Y.hom n).comp catULift.{1}).map f).toFunctor.obj ξ') ⟶ _) =
        ULift.up ((p₀₁.naturality f).hom.toNatTrans.app ξ) ≫
          (((prestableCurveStack n B).comp catULift.{1}).map f).toFunctor.map
            ((appLift a).hom.toNatTrans.app ξ') := rfl
      rw [harg, CategoryTheory.Functor.map_comp]
    change (L.app b).toFunctor.map (ULift.up (((appDown b).hom.toNatTrans.app
          (((stableMapSlicePseudofunctor Y.hom n).map f).toFunctor.obj ξ)) ≫
        (p₀₂.naturality f).hom.toNatTrans.app ξ)) =
      (L.app b).toFunctor.map (ULift.up ((p₀₁.naturality f).hom.toNatTrans.app ξ ≫
        ((prestableCurveStack n B).map f).toFunctor.map ((appDown a).hom.toNatTrans.app ξ)))
    rw [hLcomp, hRcomp]
    have hΩ := ((L.naturality f).hom.toNatTrans).naturality ((appLift a).hom.toNatTrans.app ξ')
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map, hmap a ξ'] at hΩ
    change (L.app b).toFunctor.map
        ((((prestableCurveStack n B).comp catULift.{1}).map f).toFunctor.map
          ((appLift a).hom.toNatTrans.app ξ')) ≫
        (L.naturality f).hom.toNatTrans.app (((liftStrongTrans.{1} p₀₂).app a).toFunctor.obj ξ') =
      (L.naturality f).hom.toNatTrans.app (((liftStrongTrans.{1} p₀₁).app a).toFunctor.obj ξ') ≫
        ((((Over.forget B).op.toPseudofunctor.comp (markedCurveFamilies n)).map f).toFunctor.map
          ((e.hom.as.app a).toNatTrans.app ξ')) at hΩ
    have : IsIso ((L.naturality f).hom.toNatTrans.app
        (((liftStrongTrans.{1} p₀₂).app a).toFunctor.obj ξ')) :=
      ⟨(L.naturality f).inv.toNatTrans.app _,
        Cat.Hom.hom_inv_id_toNatTrans_app (L.naturality f) _,
        Cat.Hom.inv_hom_id_toNatTrans_app (L.naturality f) _⟩
    apply (cancel_mono ((L.naturality f).hom.toNatTrans.app
      (((liftStrongTrans.{1} p₀₂).app a).toFunctor.obj ξ'))).mp
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app] at hnat
    simp only [Category.assoc] at hnat ⊢
    rw [hΩ]
    exact hnat)
  refine ⟨ep0, fun T g ξ => ?_⟩
  have hm := hmap ⟨op (Over.mk g)⟩ (ULiftHom.objUp.{1, 0} ξ)
  change (L.app ⟨op (Over.mk g)⟩).toFunctor.map
      ((appLift ⟨op (Over.mk g)⟩).hom.toNatTrans.app (ULiftHom.objUp.{1, 0} ξ)) ≫
      (mp₂.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (ULiftHom.objUp.{1, 0} ξ) = _
  rw [hm]
  change ((mp₁.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (ULiftHom.objUp.{1, 0} ξ) ≫
      (mp₂.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (ULiftHom.objUp.{1, 0} ξ)) ≫
    (mp₂.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (ULiftHom.objUp.{1, 0} ξ) = _
  rw [Category.assoc]
  have hinv : (mp₂.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (ULiftHom.objUp.{1, 0} ξ) ≫
      (mp₂.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (ULiftHom.objUp.{1, 0} ξ) = 𝟙 _ :=
    congrArg (fun t => (t.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (ULiftHom.objUp.{1, 0} ξ))
      mp₂.inv_hom_id
  rw [hinv, Category.comp_id]
  rfl

section TwoFibreProductEquiv

variable {M B C : StackInGroupoids.{u}}
variable {p₁ p₂ : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
variable {q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor}

/-- The canonical morphism `twoFibreProductStack p₁ q ⟶ twoFibreProductStack p₂ q` induced by
an invertible 2-cell `ep : p₁ ≅ p₂`. -/
def twoFibreProductStackEquivOfIsoLeft (ep : p₁ ≅ p₂) :
    (twoFibreProductStack p₁ q).toSchPseudofunctor ⟶
      (twoFibreProductStack p₂ q).toSchPseudofunctor :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p₂ q
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p₁ q)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p₁ q)
    (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p₁ q) ep.symm ≪≫
      twoFibreProductComm p₁ q)

/-- Compatibility of `twoFibreProductStackEquivOfIsoLeft ep` with the first projection. -/
def twoFibreProductStackEquivOfIsoLeft_comp_fst (ep : p₁ ≅ p₂) :
    twoFibreProductStackEquivOfIsoLeft (q := q) ep ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p₂ q ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p₁ q :=
  TauCeti.Stack.twoFiberProduct.liftCompFst p₂ q _ _ _

/-- Compatibility of `twoFibreProductStackEquivOfIsoLeft ep` with the second projection. -/
def twoFibreProductStackEquivOfIsoLeft_comp_snd (ep : p₁ ≅ p₂) :
    twoFibreProductStackEquivOfIsoLeft (q := q) ep ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p₂ q ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p₁ q :=
  TauCeti.Stack.twoFiberProduct.liftCompSnd p₂ q _ _ _

/-- `twoFibreProductStackEquivOfIsoLeft ep` is a fibrewise equivalence of stacks. -/
theorem twoFibreProductStackEquivOfIsoLeft_isEquiv (ep : p₁ ≅ p₂) :
    ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((twoFibreProductStackEquivOfIsoLeft (q := q) ep).app T).toFunctor.IsEquivalence := by
  intro T
  let F := ((twoFibreProductStackEquivOfIsoLeft (q := q) ep).app T).toFunctor
  let G := ((twoFibreProductStackEquivOfIsoLeft (q := q) ep.symm).app T).toFunctor
  have hFG : F ⋙ G ≅ 𝟭 _ := NatIso.ofComponents
    (fun x =>
      { hom :=
          { fst := 𝟙 x.fst
            snd := 𝟙 x.snd
            w := by
              change (p₁.app T).toFunctor.map (𝟙 x.fst) ≫ x.iso.hom =
                ((ep.hom.as.app T).toNatTrans.app x.fst ≫
                  (ep.inv.as.app T).toNatTrans.app x.fst ≫ x.iso.hom) ≫
                  (q.app T).toFunctor.map (𝟙 x.snd)
              have hid : (ep.hom.as.app T).toNatTrans.app x.fst ≫
                  (ep.inv.as.app T).toNatTrans.app x.fst = 𝟙 _ :=
                congrArg (fun t => (t.as.app T).toNatTrans.app x.fst) ep.hom_inv_id
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id, ← Category.assoc, hid, Category.id_comp] }
        inv :=
          { fst := 𝟙 x.fst
            snd := 𝟙 x.snd
            w := by
              change (p₁.app T).toFunctor.map (𝟙 x.fst) ≫
                  ((ep.hom.as.app T).toNatTrans.app x.fst ≫
                    (ep.inv.as.app T).toNatTrans.app x.fst ≫ x.iso.hom) =
                x.iso.hom ≫ (q.app T).toFunctor.map (𝟙 x.snd)
              have hid : (ep.hom.as.app T).toNatTrans.app x.fst ≫
                  (ep.inv.as.app T).toNatTrans.app x.fst = 𝟙 _ :=
                congrArg (fun t => (t.as.app T).toNatTrans.app x.fst) ep.hom_inv_id
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id, ← Category.assoc, hid, Category.id_comp] }
        hom_inv_id := CategoricalPullback.hom_ext (Category.id_comp _) (Category.id_comp _)
        inv_hom_id := CategoricalPullback.hom_ext (Category.id_comp _) (Category.id_comp _) })
    (fun {x y} f => CategoricalPullback.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  have hGF : G ⋙ F ≅ 𝟭 _ := NatIso.ofComponents
    (fun x =>
      { hom :=
          { fst := 𝟙 x.fst
            snd := 𝟙 x.snd
            w := by
              change (p₂.app T).toFunctor.map (𝟙 x.fst) ≫ x.iso.hom =
                ((ep.inv.as.app T).toNatTrans.app x.fst ≫
                  (ep.hom.as.app T).toNatTrans.app x.fst ≫ x.iso.hom) ≫
                  (q.app T).toFunctor.map (𝟙 x.snd)
              have hid : (ep.inv.as.app T).toNatTrans.app x.fst ≫
                  (ep.hom.as.app T).toNatTrans.app x.fst = 𝟙 _ :=
                congrArg (fun t => (t.as.app T).toNatTrans.app x.fst) ep.inv_hom_id
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id, ← Category.assoc, hid, Category.id_comp] }
        inv :=
          { fst := 𝟙 x.fst
            snd := 𝟙 x.snd
            w := by
              change (p₂.app T).toFunctor.map (𝟙 x.fst) ≫
                  ((ep.inv.as.app T).toNatTrans.app x.fst ≫
                    (ep.hom.as.app T).toNatTrans.app x.fst ≫ x.iso.hom) =
                x.iso.hom ≫ (q.app T).toFunctor.map (𝟙 x.snd)
              have hid : (ep.inv.as.app T).toNatTrans.app x.fst ≫
                  (ep.hom.as.app T).toNatTrans.app x.fst = 𝟙 _ :=
                congrArg (fun t => (t.as.app T).toNatTrans.app x.fst) ep.inv_hom_id
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id, ← Category.assoc, hid, Category.id_comp] }
        hom_inv_id := CategoricalPullback.hom_ext (Category.id_comp _) (Category.id_comp _)
        inv_hom_id := CategoricalPullback.hom_ext (Category.id_comp _) (Category.id_comp _) })
    (fun {x y} f => CategoricalPullback.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact CategoryTheory.Functor.IsEquivalence.mk' G hFG.symm hGF

end TwoFibreProductEquiv

/-- Two strong transformations into a scheme stack `schemeStack Y` that agree pointwise on all
objects are isomorphic. -/
def strongTransIsoSchemeStackOfObjEq {M : SchPseudofunctor.{u}} {Y : Scheme.{u}}
    {F₁ F₂ : M ⟶ (schemeStack Y).toSchPseudofunctor}
    (h : ∀ (T : Scheme.{u}) (x : M.obj ⟨op T⟩),
      ((F₁.app ⟨op T⟩).toFunctor.obj x).down.as = ((F₂.app ⟨op T⟩).toFunctor.obj x).down.as) :
    F₁ ≅ F₂ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => eqToIso (by
        rcases T with ⟨T⟩
        cases T with | op T =>
        have hx := h T x
        cases h1 : (F₁.app ⟨op T⟩).toFunctor.obj x with | up d1 =>
        cases d1 with | mk f1 =>
        cases h2 : (F₂.app ⟨op T⟩).toFunctor.obj x with | up d2 =>
        cases d2 with | mk f2 =>
        rw [h1, h2] at hx
        dsimp at hx
        subst hx
        rfl))
      (fun {x y} φ => by
        rcases T with ⟨T⟩
        cases T with | op T =>
        exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
          (T := T) (F := yoneda.obj Y) _ _).elim _ _)))
    (fun {a b} f => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      rcases b with ⟨b⟩
      cases b with | op Tb =>
      exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (T := Tb) (F := yoneda.obj Y) _ _).elim _ _)

/-- Pointwise identification of the image under `twoFibreProductStackEquivOfIsoLeft` (induced by
`eΦ : Φ₁ ≅ Φ₂` and `ep0 : p₀₁ ≅ p₀₂`) of an object of `twoFibreProductStack` whose comparison
isomorphism factors through `inclFibre T g`. -/
theorem sliceExtensionMap_twoFiberProduct_iso {B : Scheme.{0}}
    {F G H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {M : StackInGroupoids.{0}}
    {Φ₁ Φ₂ : M.toSchPseudofunctor ⟶ sliceExtension F}
    (eΦ : Φ₁ ≅ Φ₂)
    {p₀₁ p₀₂ : F ⟶ G}
    (ep0 : p₀₁ ≅ p₀₂)
    (q₀ : H ⟶ G)
    {hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (G.obj ⟨V⟩)}
    {hBS : G.IsStack (Scheme.fppfTopology.over B)}
    {hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (H.obj ⟨V⟩)}
    {hCS : H.IsStack (Scheme.fppfTopology.over B)}
    (T : Scheme.{0}) (g : T ⟶ B)
    (m : M.toSchPseudofunctor.obj ⟨op T⟩)
    (ξ : F.obj ⟨op (Over.mk g)⟩)
    (c : H.obj ⟨op (Over.mk g)⟩)
    (e₁ : (Φ₁.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ)
    (α₁ : (p₀₁.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅
      (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c)
    (i' : ((Φ₁ ≫ sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.obj m ≅
      ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj ((inclFibre T g).obj c))
    (hi₁ :
      ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.mapIso e₁ ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ) ≪≫
        (inclFibre T g).mapIso α₁ ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm = i') :
    let BB := StackOver.ofSlice G hBG hBS
    let CC := StackOver.ofSlice H hCG hCS
    let pp₁ : M.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor := Φ₁ ≫ sliceExtensionMap p₀₁
    let pp₂ : M.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor := Φ₂ ≫ sliceExtensionMap p₀₂
    let qq : CC.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor := sliceExtensionMap q₀
    let epp : pp₁ ≅ pp₂ :=
      Bicategory.whiskerRightIso eΦ (sliceExtensionMap p₀₁) ≪≫
        Bicategory.whiskerLeftIso Φ₂ (sliceExtensionMapIso ep0)
    let θ := twoFibreProductStackEquivOfIsoLeft (M := M) (B := BB.X) (C := CC.X)
      (p₁ := pp₁) (p₂ := pp₂) (q := qq) epp
    let e₂ : (Φ₂.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eΦ ⟨op T⟩)).app m).symm ≪≫ e₁
    let α₂ : (p₀₂.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅
        (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ep0 ⟨op (Over.mk g)⟩)).app ξ).symm ≪≫ α₁
    (θ.app ⟨op T⟩).toFunctor.obj ⟨m, (inclFibre T g).obj c, i'⟩ =
      ⟨m, (inclFibre T g).obj c,
        ((sliceExtensionMap p₀₂).app ⟨op T⟩).toFunctor.mapIso e₂ ≪≫
          eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₂ T g) ξ) ≪≫
          (inclFibre T g).mapIso α₂ ≪≫
          eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm⟩ := by
  intro BB CC pp₁ pp₂ qq epp θ e₂ α₂
  suffices hi₂ :
      ((sliceExtensionMap p₀₂).app ⟨op T⟩).toFunctor.mapIso e₂ ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₂ T g) ξ) ≪≫
        (inclFibre T g).mapIso α₂ ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm =
      ((θ.app ⟨op T⟩).toFunctor.obj ⟨m, (inclFibre T g).obj c, i'⟩).iso by
    rw [hi₂]
    rfl
  apply Iso.ext
  have hθiso : ((θ.app ⟨op T⟩).toFunctor.obj ⟨m, (inclFibre T g).obj c, i'⟩).iso.hom =
      (((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app
          ((Φ₂.app ⟨op T⟩).toFunctor.obj m) ≫
        ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.map
          ((eΦ.inv.as.app ⟨op T⟩).toNatTrans.app m)) ≫ i'.hom := rfl
  rw [hθiso, ← hi₁]
  dsimp only [e₂, α₂, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
  simp only [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
  have hnat := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (sliceExtensionMapIso ep0) ⟨op T⟩)).inv).naturality
    ((eΦ.inv.as.app ⟨op T⟩).toNatTrans.app m ≫ e₁.hom)
  simp only [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv] at hnat
  have hinv_incl :
      ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj ξ) =
        eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₂ T g) ξ) ≫
          (inclFibre T g).map ((ep0.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ≫
          eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ).symm := by
    have hhom := sliceExtensionMapIso_hom_app_inclFibre ep0 T g ξ
    have hep0_inv : (ep0.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫
        (ep0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ = 𝟙 _ :=
      congrArg (fun t => (t.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ep0.inv_hom_id
    have hhom_inv :
        eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₂ T g) ξ) ≫
          (inclFibre T g).map ((ep0.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ≫
          eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ).symm ≫
          ((sliceExtensionMapIso ep0).hom.as.app ⟨op T⟩).toNatTrans.app
            ((inclFibre T g).obj ξ) = 𝟙 _ := by
      rw [hhom]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← CategoryTheory.Functor.map_comp_assoc, hep0_inv, CategoryTheory.Functor.map_id,
        Category.id_comp, eqToHom_trans, eqToHom_refl]
    have hhom_right :
        ((sliceExtensionMapIso ep0).hom.as.app ⟨op T⟩).toNatTrans.app
            ((inclFibre T g).obj ξ) ≫
          ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app
            ((inclFibre T g).obj ξ) = 𝟙 _ :=
      congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj ξ))
        (sliceExtensionMapIso ep0).hom_inv_id
    calc
      ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj ξ)
        = 𝟙 _ ≫ ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app
            ((inclFibre T g).obj ξ) := (Category.id_comp _).symm
      _ = (eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₂ T g) ξ) ≫
            (inclFibre T g).map ((ep0.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ≫
            eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ).symm ≫
            ((sliceExtensionMapIso ep0).hom.as.app ⟨op T⟩).toNatTrans.app
              ((inclFibre T g).obj ξ)) ≫
          ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app
            ((inclFibre T g).obj ξ) := by
            rw [hhom_inv]
            rfl
      _ = eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₂ T g) ξ) ≫
            (inclFibre T g).map ((ep0.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ≫
            eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ).symm := by
            simp only [Category.assoc, hhom_right]
            exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hmc₁ := ((sliceExtensionMap p₀₂).app ⟨op T⟩).toFunctor.map_comp
    ((eΦ.inv.as.app ⟨op T⟩).toNatTrans.app m) e₁.hom
  have hmc₂ := ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.map_comp
    ((eΦ.inv.as.app ⟨op T⟩).toNatTrans.app m) e₁.hom
  have hnat' :
      (((sliceExtensionMap p₀₂).app ⟨op T⟩).toFunctor.map
          ((eΦ.inv.as.app ⟨op T⟩).toNatTrans.app m) ≫
        ((sliceExtensionMap p₀₂).app ⟨op T⟩).toFunctor.map e₁.hom) ≫
      ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj ξ) =
      ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app
          ((Φ₂.app ⟨op T⟩).toFunctor.obj m) ≫
      ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.map
          ((eΦ.inv.as.app ⟨op T⟩).toNatTrans.app m) ≫
        ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.map e₁.hom :=
    (congrArg (· ≫ _) hmc₁.symm).trans (hnat.trans (congrArg (_ ≫ ·) hmc₂))
  let u₁ := ((sliceExtensionMap p₀₂).app ⟨op T⟩).toFunctor.map
    ((eΦ.inv.as.app ⟨op T⟩).toNatTrans.app m)
  let u₂ := ((sliceExtensionMap p₀₂).app ⟨op T⟩).toFunctor.map e₁.hom
  let eq2 := eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₂ T g) ξ)
  let v₁ := (inclFibre T g).map ((ep0.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ)
  let v₂ := (inclFibre T g).map α₁.hom
  let eqq := eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm
  let t₁ := ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app
    ((Φ₂.app ⟨op T⟩).toFunctor.obj m)
  let w₁ := ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.map
    ((eΦ.inv.as.app ⟨op T⟩).toNatTrans.app m)
  let w₂ := ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.map e₁.hom
  let t₂ := ((sliceExtensionMapIso ep0).inv.as.app ⟨op T⟩).toNatTrans.app
    ((inclFibre T g).obj ξ)
  let eq1inv := eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ).symm
  let eq1 := eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ)
  have heq1 : eq1inv ≫ eq1 = 𝟙 _ := (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hcat : ∀ {𝒟 : Type 1} [Category.{0} 𝒟]
      {x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₂ y₃ y₄ : 𝒟}
      (u₁ : x₁ ⟶ x₂) (u₂ : x₂ ⟶ x₃) (eq2 : x₃ ⟶ x₄) (v₁ : x₄ ⟶ x₅)
      (v₂ : x₅ ⟶ x₆) (eqq : x₆ ⟶ x₇)
      (t₁ : x₁ ⟶ y₂) (w₁ : y₂ ⟶ y₃) (w₂ : y₃ ⟶ y₄) (t₂ : x₃ ⟶ y₄)
      (eq1inv : x₅ ⟶ y₄) (eq1 : y₄ ⟶ x₅),
      t₂ = eq2 ≫ v₁ ≫ eq1inv →
      (u₁ ≫ u₂) ≫ t₂ = t₁ ≫ (w₁ ≫ w₂) →
      eq1inv ≫ eq1 = 𝟙 x₅ →
      (u₁ ≫ u₂) ≫ eq2 ≫ (v₁ ≫ v₂) ≫ eqq = (t₁ ≫ w₁) ≫ (w₂ ≫ eq1 ≫ v₂ ≫ eqq) := by
    intro 𝒟 _ x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₂ y₃ y₄ u₁ u₂ eq2 v₁ v₂ eqq t₁ w₁ w₂ t₂ eq1inv eq1 ht2 hnt heq
    calc
      (u₁ ≫ u₂) ≫ eq2 ≫ (v₁ ≫ v₂) ≫ eqq
        = (u₁ ≫ u₂) ≫ eq2 ≫ v₁ ≫ (𝟙 x₅) ≫ v₂ ≫ eqq := by
            simp only [Category.id_comp, Category.assoc]
      _ = (u₁ ≫ u₂) ≫ eq2 ≫ v₁ ≫ (eq1inv ≫ eq1) ≫ v₂ ≫ eqq := by rw [heq]
      _ = ((u₁ ≫ u₂) ≫ (eq2 ≫ v₁ ≫ eq1inv)) ≫ eq1 ≫ v₂ ≫ eqq := by simp only [Category.assoc]
      _ = ((u₁ ≫ u₂) ≫ t₂) ≫ eq1 ≫ v₂ ≫ eqq := by rw [ht2]
      _ = (t₁ ≫ (w₁ ≫ w₂)) ≫ eq1 ≫ v₂ ≫ eqq := by rw [hnt]
      _ = (t₁ ≫ w₁) ≫ (w₂ ≫ eq1 ≫ v₂ ≫ eqq) := by simp only [Category.assoc]
  exact hcat u₁ u₂ eq2 v₁ v₂ eqq t₁ w₁ w₂ t₂ eq1inv eq1 hinv_incl hnat' heq1

/-- For two witnesses of `IsMixedStableMapTargetMap` with 2-isomorphic classifying maps `eΦ : Φ₁ ≅ Φ₂`,
there exists `epp : Φ₁ ≫ sliceExtensionMap p₀₁ ≅ Φ₂ ≫ sliceExtensionMap p₀₂` such that the induced
fibrewise equivalence `θ := twoFibreProductStackEquivOfIsoLeft epp` satisfies `θ ≫ F₂ ≅ F₁`. -/
theorem isMixedStableMapTargetMap_comp_iso {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    {M : StackInGroupoids.{0}}
    {Φ₁ Φ₂ : M.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
    (eΦ : Φ₁ ≅ Φ₂)
    {p₀₁ p₀₂ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
    {mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    {mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    {hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩)}
    {hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B)}
    {hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩)}
    {hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)}
    {F₁ : (TauCeti.Stack.twoFiberProduct (Φ₁ ≫ sliceExtensionMap p₀₁)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
      (schemeStack Y.left).toSchPseudofunctor}
    {F₂ : (TauCeti.Stack.twoFiberProduct (Φ₂ ≫ sliceExtensionMap p₀₂)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
      (schemeStack Y.left).toSchPseudofunctor}
    (hF₁ : IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F₁)
    (hF₂ : IsMixedStableMapTargetMap Y n Φ₂ p₀₂ mp₂ F₂) :
    let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
    let pp₁ : M.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor := Φ₁ ≫ sliceExtensionMap p₀₁
    let pp₂ : M.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor := Φ₂ ≫ sliceExtensionMap p₀₂
    let qq : CC.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    ∃ (epp : pp₁ ≅ pp₂),
      Nonempty ((twoFibreProductStackEquivOfIsoLeft (M := M) (B := BB.X) (C := CC.X)
        (p₁ := pp₁) (p₂ := pp₂) (q := qq) epp) ≫ F₂ ≅ F₁) := by
  intro BB CC pp₁ pp₂ qq
  let q₀ := (universalPrestableCurve.{0} n).projectionOver B
  obtain ⟨ep0, hep0⟩ := exists_iso_p0_of_mp_over Y n p₀₁ p₀₂ mp₁ mp₂
  let epp : pp₁ ≅ pp₂ :=
    Bicategory.whiskerRightIso eΦ (sliceExtensionMap p₀₁) ≪≫
      Bicategory.whiskerLeftIso Φ₂ (sliceExtensionMapIso ep0)
  let θ := twoFibreProductStackEquivOfIsoLeft (M := M) (B := BB.X) (C := CC.X)
    (p₁ := pp₁) (p₂ := pp₂) (q := qq) epp
  refine ⟨epp, ⟨strongTransIsoSchemeStackOfObjEq fun T x => ?_⟩⟩
  rcases x with ⟨m, c_ext, i⟩
  let g : T ⟶ B := SliceExtension.g c_ext
  let c : ((universalPrestableCurve.{0} n).over B).obj ⟨op (Over.mk g)⟩ :=
    (SliceExtension.base_eq c_ext).symm ▸ c_ext.1.fiber
  have hc_ext : (inclFibre T g).obj c = c_ext := SliceExtension.mk_eta c_ext
  let a₁ := (Φ₁.app ⟨op T⟩).toFunctor.obj m
  let g₁ : T ⟶ B := SliceExtension.g a₁
  have hg₁ : g₁ = g := by
    have h1 : SliceExtension.g (((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.obj a₁) =
        SliceExtension.g (((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj c_ext) := by
      have hg_of_hom : ∀ {a b : (sliceExtension (prestableCurveStack n B)).obj ⟨op T⟩} (_ : a ⟶ b),
          SliceExtension.g a = SliceExtension.g b := by
        intro a b φ
        rcases a with ⟨⟨⟨Ta, _, ga⟩, qa⟩, hTa⟩
        rcases b with ⟨⟨⟨Tb, _, gb⟩, qb⟩, hTb⟩
        change Ta = T at hTa
        change Tb = T at hTb
        subst hTa
        subst hTb
        have hbase : φ.1.base.left = 𝟙 _ := by
          have : (totalProj (prestableCurveStack n B)).IsHomLift (𝟙 Tb) φ.1 := φ.2
          have := IsHomLift.fac' (totalProj (prestableCurveStack n B)) (𝟙 Tb) φ.1
          simpa [totalProj, Pseudofunctor.CoGrothendieck.forget] using this
        have hw : φ.1.base.left ≫ gb = ga := φ.1.base.w
        rw [hbase, Category.id_comp] at hw
        exact hw.symm
      exact hg_of_hom i.hom
    have h2 : SliceExtension.g (((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.obj a₁) = g₁ :=
      sliceExtensionMap_app_g p₀₁ T a₁
    have h3 : SliceExtension.g (((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj c_ext) = g :=
      sliceExtensionMap_app_g q₀ T c_ext
    exact h2.symm.trans (h1.trans h3)
  let ξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩ :=
    hg₁ ▸ ((SliceExtension.base_eq a₁).symm ▸ a₁.1.fiber)
  have hξ : (inclFibre T g).obj ξ = a₁ := by
    have haux : ∀ {g' : T ⟶ B} (h : g₁ = g'),
        (inclFibre T g').obj (h ▸ ((SliceExtension.base_eq a₁).symm ▸ a₁.1.fiber)) = a₁ := by
      rintro _ rfl
      exact SliceExtension.mk_eta a₁
    exact haux hg₁
  have hgoal : ∀ (c' : (sliceExtension ((universalPrestableCurve.{0} n).over B)).obj ⟨op T⟩)
      (hc' : (inclFibre T g).obj c = c')
      (i' : (pp₁.app ⟨op T⟩).toFunctor.obj m ≅ (qq.app ⟨op T⟩).toFunctor.obj c'),
      (((θ ≫ F₂).app ⟨op T⟩).toFunctor.obj ⟨m, c', i'⟩).down.as =
        ((F₁.app ⟨op T⟩).toFunctor.obj ⟨m, c', i'⟩).down.as := by
    rintro _ rfl i'
    let e₁ : (Φ₁.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ := eqToIso hξ.symm
    let iMid : (inclFibre T g).obj ((p₀₁.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) ≅
        (inclFibre T g).obj ((q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c) :=
      eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ).symm ≪≫
        ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.mapIso e₁.symm ≪≫
        i' ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c)
    let α₁ : (p₀₁.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅
        (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c :=
      { hom := (inclFibre T g).preimage iMid.hom
        inv := (inclFibre T g).preimage iMid.inv
        hom_inv_id := (inclFibre T g).map_injective (by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
            CategoryTheory.Functor.map_preimage, iMid.hom_inv_id,
            CategoryTheory.Functor.map_id])
        inv_hom_id := (inclFibre T g).map_injective (by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
            CategoryTheory.Functor.map_preimage, iMid.inv_hom_id,
            CategoryTheory.Functor.map_id]) }
    have hi₁ :
        ((sliceExtensionMap p₀₁).app ⟨op T⟩).toFunctor.mapIso e₁ ≪≫
          eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₁ T g) ξ) ≪≫
          (inclFibre T g).mapIso α₁ ≪≫
          eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm = i' := by
      apply Iso.ext
      dsimp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, α₁]
      rw [CategoryTheory.Functor.map_preimage]
      dsimp only [iMid, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
        ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
    let e₂ : (Φ₂.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eΦ ⟨op T⟩)).app m).symm ≪≫ e₁
    let α₂ : (p₀₂.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅
        (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ep0 ⟨op (Over.mk g)⟩)).app ξ).symm ≪≫ α₁
    have hθobj : (θ.app ⟨op T⟩).toFunctor.obj ⟨m, (inclFibre T g).obj c, i'⟩ =
        ⟨m, (inclFibre T g).obj c,
          ((sliceExtensionMap p₀₂).app ⟨op T⟩).toFunctor.mapIso e₂ ≪≫
            eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀₂ T g) ξ) ≪≫
            (inclFibre T g).mapIso α₂ ≪≫
            eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm⟩ :=
      sliceExtensionMap_twoFiberProduct_iso eΦ ep0 q₀ (hBG := hBG) (hBS := hBS)
        (hCG := hCG) (hCS := hCS) T g m ξ c e₁ α₁ i' hi₁
    have hv₁ := hF₁.apply T g ξ m e₁ c α₁
    have hv₂ := hF₂.apply T g ξ m e₂ c α₂
    change ((F₂.app ⟨op T⟩).toFunctor.obj ((θ.app ⟨op T⟩).toFunctor.obj
      ⟨m, (inclFibre T g).obj c, i'⟩)).down.as = _
    rw [hθobj, hv₂, ← hi₁, hv₁]
    congr 2
    congr 1
    have hfam :
        (MarkedCurveSections.familyHom α₂.inv).left.hom ≫
            ((mp₂.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom =
          (MarkedCurveSections.familyHom α₁.inv).left.hom ≫
            ((mp₁.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom := by
      have hα2inv : α₂.inv = α₁.inv ≫ (ep0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ := by
        simp only [α₂, Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom]
      rw [hα2inv]
      have hcomp := congrArg (fun f : (MarkedCurveSections.familyOf _).space ⟶ _ => f.left.hom)
        (show MarkedCurveSections.familyHom (α₁.inv ≫
            (ep0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) =
          MarkedCurveSections.familyHom α₁.inv ≫
            MarkedCurveSections.familyHom ((ep0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) by
          unfold MarkedCurveSections.familyHom
          rw [CategoryTheory.Functor.map_comp]
          rfl)
      rw [hcomp]
      change ((MarkedCurveSections.familyHom α₁.inv).left.hom ≫
          (MarkedCurveSections.familyHom
            ((ep0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ)).left.hom) ≫
          ((mp₂.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom = _
      rw [Category.assoc]
      congr 1
      exact congrArg (fun m => m.hom.iso.hom.1.left.hom) (hep0 T g ξ)
    exact hfam
  exact hgoal c_ext hc_ext i

end HodgeAtoms.Stack
