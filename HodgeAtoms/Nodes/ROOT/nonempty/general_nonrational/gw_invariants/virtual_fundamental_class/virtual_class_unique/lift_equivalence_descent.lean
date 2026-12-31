module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.unlift_lift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.collapse

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w u₁ w₁ v₁

/-- Let `A`, `F`, `G` be pseudofunctors into categories, and let `e : A ⟶ F.comp catULift` and
`e' : A ⟶ G.comp catULift` be strong transformations that are equivalences at every object.
Then there is a strong transformation `theta : F ⟶ G` that is an equivalence at every object,
such that `e ≫ liftStrongTrans theta ≅ e'`; moreover any pair of maps `a : F ⟶ H` and
`b : G ⟶ H` whose compositions with `e` and `e'` agree up to isomorphism satisfy
`theta ≫ b ≅ a`. -/
theorem lift_equivalence_descent
    {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {A : B ⥤ᵖ Cat.{max u w, u + 1}}
    {F G : B ⥤ᵖ Cat.{u, u + 1}}
    (e : A ⟶ F.comp catULift.{w})
    (e' : A ⟶ G.comp catULift.{w})
    (he : ∀ T, (e.app T).toFunctor.IsEquivalence)
    (he' : ∀ T, (e'.app T).toFunctor.IsEquivalence) :
    ∃ theta : F ⟶ G,
      (∀ T, (theta.app T).toFunctor.IsEquivalence) ∧
      Nonempty (e ≫ liftStrongTrans.{w} theta ≅ e') ∧
      (∀ {H : B ⥤ᵖ Cat.{u, u + 1}} (a : F ⟶ H) (b : G ⟶ H),
        Nonempty (e ≫ liftStrongTrans.{w} a ≅ e' ≫ liftStrongTrans.{w} b) →
        Nonempty (theta ≫ b ≅ a)) := by
  haveI : ∀ T, (e.app T).toFunctor.IsEquivalence := he
  let E : Bicategory.Equivalence A (F.comp catULift.{w}) := e.equivalenceOfIsEquivalence
  let theta : F ⟶ G := unliftStrongTrans.{w} (E.inv ≫ e')
  have hthetaIso : Nonempty (liftStrongTrans.{w} theta ≅ E.inv ≫ e') := by
    refine ⟨?_⟩
    exact (Pseudofunctor.StrongTrans.isoMk
      (fun T => liftUnliftStrongTransAppIso (E.inv ≫ e') T)
      (fun {a b} f => liftUnliftStrongTransAppIso_naturality (E.inv ≫ e') f)).symm
  have h2 : Nonempty (e ≫ liftStrongTrans.{w} theta ≅ e') := by
    obtain ⟨hθ⟩ := hthetaIso
    refine ⟨?_⟩
    exact Bicategory.whiskerLeftIso e hθ ≪≫
      (Bicategory.associator e E.inv e').symm ≪≫
      Bicategory.whiskerRightIso E.unit.symm e' ≪≫
      Bicategory.leftUnitor e'
  have h1 : ∀ T, (theta.app T).toFunctor.IsEquivalence := by
    intro T
    obtain ⟨hθ⟩ := hthetaIso
    have hH : ((E.inv ≫ e').app T).toFunctor.IsEquivalence := by
      have hInv : (E.inv.app T).toFunctor.IsEquivalence :=
        Bicategory.Equivalence.isEquivalence_inv_app E T
      have hE' := he' T
      rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
      infer_instance
    have hLiftApp : ((liftStrongTrans.{w} theta).app T).toFunctor.IsEquivalence :=
      strongTrans_app_isEquivalence_of_iso hθ.symm T hH
    rw [liftStrongTrans_app] at hLiftApp
    rw [catULift_map_toFunctor] at hLiftApp
    haveI hupG : (CategoryTheory.ULiftHom.up :
        G.obj T ⥤ CategoryTheory.ULiftHom.{w} (G.obj T)).IsEquivalence :=
      CategoryTheory.ULiftHom.equiv.isEquivalence_functor
    haveI hdown : (CategoryTheory.ULiftHom.down :
        CategoryTheory.ULiftHom.{w} (F.obj T) ⥤ F.obj T).IsEquivalence :=
      CategoryTheory.ULiftHom.equiv.isEquivalence_inverse
    have hDownTheta : (CategoryTheory.ULiftHom.down ⋙ (theta.app T).toFunctor :
        CategoryTheory.ULiftHom.{w} (F.obj T) ⥤ G.obj T).IsEquivalence := by
      haveI hComp : ((CategoryTheory.ULiftHom.down ⋙ (theta.app T).toFunctor) ⋙
          (CategoryTheory.ULiftHom.up :
            G.obj T ⥤ CategoryTheory.ULiftHom.{w} (G.obj T))).IsEquivalence := hLiftApp
      exact Functor.isEquivalence_of_comp_right
        (CategoryTheory.ULiftHom.down ⋙ (theta.app T).toFunctor)
        (CategoryTheory.ULiftHom.up :
          G.obj T ⥤ CategoryTheory.ULiftHom.{w} (G.obj T))
    exact Functor.isEquivalence_of_comp_left
      (CategoryTheory.ULiftHom.down :
        CategoryTheory.ULiftHom.{w} (F.obj T) ⥤ F.obj T)
      (theta.app T).toFunctor
  have h3 : ∀ {H : B ⥤ᵖ Cat.{u, u + 1}} (a : F ⟶ H) (b : G ⟶ H),
      Nonempty (e ≫ liftStrongTrans.{w} a ≅ e' ≫ liftStrongTrans.{w} b) →
      Nonempty (theta ≫ b ≅ a) := by
    intro H a b h
    obtain ⟨hab⟩ := h
    obtain ⟨hθ⟩ := hthetaIso
    have hlift : liftStrongTrans.{w} theta ≫ liftStrongTrans.{w} b ≅
        liftStrongTrans.{w} a :=
      Bicategory.whiskerRightIso hθ (liftStrongTrans.{w} b) ≪≫
        Bicategory.associator E.inv e' (liftStrongTrans.{w} b) ≪≫
        Bicategory.whiskerLeftIso E.inv hab.symm ≪≫
        (Bicategory.associator E.inv e (liftStrongTrans.{w} a)).symm ≪≫
        Bicategory.whiskerRightIso E.counit (liftStrongTrans.{w} a) ≪≫
        Bicategory.leftUnitor (liftStrongTrans.{w} a)
    have hu : unliftStrongTrans.{w} (liftStrongTrans.{w} theta ≫ liftStrongTrans.{w} b) ≅
        unliftStrongTrans.{w} (liftStrongTrans.{w} a) := unliftStrongTransIso hlift
    rw [unliftStrongTrans_vcomp] at hu
    have iθ : Nonempty (unliftStrongTrans.{w} (liftStrongTrans.{w} theta) ≅ theta) :=
      nonempty_unliftStrongTrans_liftStrongTrans_iso theta
    have ib : Nonempty (unliftStrongTrans.{w} (liftStrongTrans.{w} b) ≅ b) :=
      nonempty_unliftStrongTrans_liftStrongTrans_iso b
    have ia : Nonempty (unliftStrongTrans.{w} (liftStrongTrans.{w} a) ≅ a) :=
      nonempty_unliftStrongTrans_liftStrongTrans_iso a
    obtain ⟨iθ⟩ := iθ
    obtain ⟨ib⟩ := ib
    obtain ⟨ia⟩ := ia
    refine ⟨?_⟩
    exact Bicategory.whiskerLeftIso theta ib.symm ≪≫
      Bicategory.whiskerRightIso iθ.symm (unliftStrongTrans.{w} (liftStrongTrans.{w} b)) ≪≫
      hu ≪≫ ia
  exact ⟨theta, h1, h2, h3⟩

end HodgeAtoms.Stack
