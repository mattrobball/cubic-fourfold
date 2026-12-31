module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.extra.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Unpack the absolute lift, retaining both projection comparisons on the
same equivalence, with the changes of universe recorded by heterogeneous equality. -/
theorem universalLift_both_projections
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) :
    ∃ (hC : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) =
      C.toSchPseudofunctor)
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (iC : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1}),
    h = Eq.rec (motive := fun P _ => P ⟶
        (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)
      (sliceToBase ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))) hC ∧
    IsSliceInclusion.{1, 0, 0, 1} (degreeStableMapProperty Y n β).fullsubcategory iM ∧
    IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC ∧
    IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU ∧
    (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
    (∃ X' : (tautologicalCurve Y n β).1 ⟶
        (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (stableMapDMRealization Y n β).X.toSchPseudofunctor).comp catULift.{1}),
      HEq X' (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))) ∧
      Nonempty (X' ≅ (tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM)) ∧
    (∃ X' : (tautologicalCurve Y n β).1 ⟶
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
                (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P) iC hC))) ∧
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F := by
  obtain ⟨hC, iM, iC, iU, eAbs, hh, hiM, hiC, hiU, heAbs, hπ, hp, ht⟩ := hF
  have hf := strongTrans_of_eqRec_iso_aux_public hπ
  have hs := strongTrans_of_eqRec_iso_aux_public hp
  exact ⟨hC, iM, iC, iU, eAbs, hh, hiM, hiC, hiU, heAbs, hf, hs, ht⟩

end HodgeAtoms.Stack
