module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.projection_transport

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular

namespace HodgeAtoms.Stack

attribute [local instance] degreeStableMapProperty_isClosed


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of slice inclusions expressed directly on the two bundled stacks. -/
theorem ofSlice_inclusionIso
    {S : Scheme.{0}}
    {D D' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (D.obj ⟨T⟩))
    (hS : D.IsStack (Scheme.fppfTopology.over S))
    (hG' : ∀ T : (Over S)ᵒᵖ, IsGroupoid (D'.obj ⟨T⟩))
    (hS' : D'.IsStack (Scheme.fppfTopology.over S))
    (l : D' ⟶ D)
    (iM : D ⟶ (Over.forget S).op.toPseudofunctor.comp
      (StackOver.ofSlice D hG hS).X.toSchPseudofunctor)
    (iM' : D' ⟶ (Over.forget S).op.toPseudofunctor.comp
      (StackOver.ofSlice D' hG' hS').X.toSchPseudofunctor)
    (hj : IsSliceInclusion.{1,0,0,1} D iM) (hj' : IsSliceInclusion.{1,0,0,1} D' iM') :
    let g : (StackOver.ofSlice D' hG' hS').X.toSchPseudofunctor ⟶
        (StackOver.ofSlice D hG hS).X.toSchPseudofunctor := sliceExtensionMap l
    Nonempty (iM' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g ≅ l ≫ iM) := by
  intro g
  exact @sliceInclusion_mapIso S D' D l iM' iM hj' hj

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The restricted equivalence preserves the first absolute projection. -/
theorem universalLift_fst
    (Y Y' : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X B)
    (q : StackInGroupoids.Hom C B)
    (l : (degreeStableMapProperty Y' n β').fullsubcategory ⟶
      (degreeStableMapProperty Y n β).fullsubcategory)
    (hg : ∀ T, ((sliceExtensionMap l).app T).toFunctor.IsEquivalence)
    (c : StackInGroupoids.Hom (twoFibreProductStack p' q) (twoFibreProductStack p q))
    (cf : c ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} p q ≅
      TauCeti.Stack.twoFiberProduct.fst.{1,0} p' q ≫ sliceExtensionMap l)
    (m : (tautologicalCurve Y' n β').1 ⟶ (tautologicalCurve Y n β).1)
    (mf : m ≫ (tautologicalCurve Y n β).2 ≅
      (tautologicalCurve Y' n β').2 ≫ liftStrongTrans.{1} l)
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (iM' : (degreeStableMapProperty Y' n β').fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (stableMapDMRealization Y' n β').X.toSchPseudofunctor)
    (hj : IsSliceInclusion.{1,0,0,1} (degreeStableMapProperty Y n β).fullsubcategory iM)
    (hj' : IsSliceInclusion.{1,0,0,1} (degreeStableMapProperty Y' n β').fullsubcategory iM')
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1})
    (iU' : (tautologicalCurve Y' n β').1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y' n β').1))
    (eAbs' : sliceExtension (tautologicalCurve Y' n β').1 ⟶
      (twoFibreProductStack p' q).toSchPseudofunctor.comp catULift.{1})
    (d : iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (eAbs' ≫ liftStrongTrans.{1} c) ≅ m ≫ iU ≫
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft eAbs)
    (hf : ∃ X' : (tautologicalCurve Y n β).1 ⟶
        (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (stableMapDMRealization Y n β).X.toSchPseudofunctor).comp catULift.{1}),
      HEq X' (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))) ∧
      Nonempty (X' ≅ (tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM)) :
    ∃ X' : (tautologicalCurve Y' n β').1 ⟶
        (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (stableMapDMRealization Y' n β').X.toSchPseudofunctor).comp catULift.{1}),
      HEq X' (iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs' ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' q))) ∧
      Nonempty (X' ≅ (tautologicalCurve Y' n β').2 ≫ liftStrongTrans.{1} iM') := by
  let g : (stableMapDMRealization Y' n β').X.toSchPseudofunctor ⟶
      (stableMapDMRealization Y n β).X.toSchPseudofunctor := sliceExtensionMap l
  obtain ⟨u⟩ := ofSlice_inclusionIso
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y' n β')
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y' n β')
    l iM iM' hj hj'
  exact @restrictedComparison_fst (Spec (.of ℂ))
      (tautologicalCurve Y n β).1 (tautologicalCurve Y' n β').1
      (twoFibreProductStack p q).toSchPseudofunctor (twoFibreProductStack p' q).toSchPseudofunctor
      (stableMapDMRealization Y n β).X.toSchPseudofunctor (stableMapDMRealization Y' n β').X.toSchPseudofunctor
      (degreeStableMapProperty Y n β).fullsubcategory (degreeStableMapProperty Y' n β').fullsubcategory
      m iU iU' eAbs eAbs' c d g hg
      (TauCeti.Stack.twoFiberProduct.fst.{1,0} p q) (TauCeti.Stack.twoFiberProduct.fst.{1,0} p' q)
      cf l (tautologicalCurve Y n β).2 (tautologicalCurve Y' n β').2 mf iM iM' u
      hf

set_option backward.isDefEq.respectTransparency false in
/-- The restricted equivalence preserves the projection to the prestable curve. -/
theorem universalLift_snd
    (Y Y' : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y' n β').IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X B)
    (q : StackInGroupoids.Hom C B)
    (c : StackInGroupoids.Hom (twoFibreProductStack p' q) (twoFibreProductStack p q))
    (cs : c ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} p q ≅ TauCeti.Stack.twoFiberProduct.snd.{1,0} p' q)
    (m : (tautologicalCurve Y' n β').1 ⟶ (tautologicalCurve Y n β).1)
    (ms : let S := Spec (.of ℂ)
          let r := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
            markedCurveStackLiftToFamilies n S
          m ≫ TauCeti.Stack.twoFiberProduct.snd.{0,1} (degreeForgetfulMorphism Y n β) r ≅
            TauCeti.Stack.twoFiberProduct.snd.{0,1} (degreeForgetfulMorphism Y' n β') r)
    (hC : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) =
      C.toSchPseudofunctor)
    (iC : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1})
    (iU' : (tautologicalCurve Y' n β').1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y' n β').1))
    (eAbs' : sliceExtension (tautologicalCurve Y' n β').1 ⟶
      (twoFibreProductStack p' q).toSchPseudofunctor.comp catULift.{1})
    (d : iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (eAbs' ≫ liftStrongTrans.{1} c) ≅ m ≫ iU ≫
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft eAbs)
    (hs : ∃ X' : (tautologicalCurve Y n β).1 ⟶
        (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          C.toSchPseudofunctor).comp catULift.{1}),
      HEq X' (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))) ∧
      Nonempty (X' ≅
        (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y n β)
          (liftStrongTrans.{1}
              ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
            markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) ≫
          liftStrongTrans.{1}
            (Eq.rec (motive := fun P _ =>
              ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
                (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P) iC hC))) :
    ∃ X' : (tautologicalCurve Y' n β').1 ⟶
        (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          C.toSchPseudofunctor).comp catULift.{1}),
      HEq X' (iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs' ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p' q))) ∧
      Nonempty (X' ≅
        (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y' n β')
          (liftStrongTrans.{1}
              ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
            markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) ≫
          liftStrongTrans.{1}
            (Eq.rec (motive := fun P _ =>
              ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
                (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P) iC hC)) := by
  exact restrictedComparison_snd
      (U := (twoFibreProductStack p q).toSchPseudofunctor)
      (U' := (twoFibreProductStack p' q).toSchPseudofunctor)
      (V := C.toSchPseudofunctor) m iU iU' eAbs eAbs' c d
      (TauCeti.Stack.twoFiberProduct.snd.{1,0} p q) (TauCeti.Stack.twoFiberProduct.snd.{1,0} p' q)
      cs _ _ ms _ hs

end HodgeAtoms.Stack
