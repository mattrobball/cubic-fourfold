module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to test the absolute comparison on the images of slice objects. -/
theorem onComparison_of_point_eq
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (i : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (a : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hi : IsSliceInclusion.{1,0,1,1} (tautologicalCurve Y n β).1 i)
    (ha : ∀ T : Scheme.{0}, (a.app ⟨op T⟩).toFunctor.IsEquivalence)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (h : ∀ T (x : (tautologicalCurve Y n β).1.obj T),
      ((F.app ⟨op T.as.unop.left⟩).toFunctor.obj
        ((a.app ⟨op T.as.unop.left⟩).toFunctor.obj ((i.app T).toFunctor.obj x))).down.as =
      universalTargetCodomainPoint Y ((universalTargetMorphism Y n β).app T |>.toFunctor.obj x)) :
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q i a F := by
  obtain ⟨G, hG⟩ := exists_targetMap_onComparison Y n β p q i a hi ha
  suffices F = G by exact this.symm ▸ hG
  apply strongTrans_eq_of_pt (C := Scheme.{0}) (P := yoneda.obj Y.scheme)
  intro T u
  let := ha T
  let A := (a.app ⟨op T⟩).toFunctor
  obtain ⟨k, x, ⟨ix⟩⟩ := exists_sliceLift_of_isSliceInclusion hi (A.objPreimage u)
  let t := LocallyDiscrete.mk (op (Over.mk k))
  let d := (ULiftHom.down (C := (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩)).mapIso
    (A.mapIso ix ≪≫ A.objObjPreimageIso u)
  exact (schemeStack_point_eq_of_iso F d).symm.trans
    ((h t x).trans ((onComparison_point_eq Y n β p q i a G hG t x).symm.trans
      (schemeStack_point_eq_of_iso G d)))

set_option backward.isDefEq.respectTransparency false in
/-- A comparison commuting on the tautological curve transports the absolute target condition. -/
theorem onComparison_postcomp
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ⟶ Y'.scheme) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X B)
    (q : StackInGroupoids.Hom C B)
    (i : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (a : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (i' : (tautologicalCurve Y' n β').1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y' n β').1))
    (a' : sliceExtension (tautologicalCurve Y' n β').1 ⟶
      (TauCeti.Stack.twoFiberProduct p' q).comp catULift.{1})
    (hi' : IsSliceInclusion.{1,0,1,1} (tautologicalCurve Y' n β').1 i')
    (ha' : ∀ T : Scheme.{0}, (a'.app ⟨op T⟩).toFunctor.IsEquivalence)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q i a F)
    (c : StackInGroupoids.Hom (twoFibreProductStack p' q) (twoFibreProductStack p q))
    (m : (tautologicalCurve Y' n β').1 ⟶ (tautologicalCurve Y n β).1)
    (d : i' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (a' ≫ liftStrongTrans.{1} c) ≅
      m ≫ i ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft a)
    (hv : ∀ T (x : (tautologicalCurve Y' n β').1.obj T),
        ∃ v : T.as.unop.left ⟶ Y.scheme,
          ((universalTargetMorphism Y n β).app T).toFunctor.obj
            ((m.app T).toFunctor.obj x) = ULift.up (Discrete.mk v) ∧
          ((universalTargetMorphism Y' n β').app T).toFunctor.obj x =
            ULift.up (Discrete.mk (v ≫ e))) :
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y' n β' p' q i' a'
      (c.vcomp (F.vcomp (schemeStackMap e))) := by
  apply onComparison_of_point_eq Y' n β' p' q i' a' hi' ha'
  intro T x
  obtain ⟨v, h₁, h₂⟩ := hv T x
  have h₃ := onComparison_point_eq Y n β p q i a F hF T ((m.app T).toFunctor.obj x)
  rw [h₁, universalTargetCodomainPoint_of_ulift] at h₃
  rw [h₂, universalTargetCodomainPoint_of_ulift]
  let t := LocallyDiscrete.mk (op T.as.unop.left)
  let u := (a'.app t).toFunctor.obj ((i'.app T).toFunctor.obj x)
  let w := (a.app t).toFunctor.obj ((i.app T).toFunctor.obj ((m.app T).toFunctor.obj x))
  have j : ((liftStrongTrans.{1} c).app t).toFunctor.obj u ≅ w :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d T)).app x
  rw [liftStrongTrans_app, catULift_map_toFunctor] at j
  let k := (ULiftHom.down (C := (twoFibreProductStack p q).toSchPseudofunctor.obj t)).mapIso j
  exact (HodgeAtoms.pt_schemeStackMap_apply e
    ((F.app t).toFunctor.obj ((c.app t).toFunctor.obj u))).trans
      (congrArg (· ≫ e) ((schemeStack_point_eq_of_iso F k).trans h₃))

end HodgeAtoms.Stack
