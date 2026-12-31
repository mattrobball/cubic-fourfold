module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.extra.api

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Assemble the full absolute target lift from the absolute comparison plus the two
projection compatibilities (first and second projection) and fibrewise equivalence. -/
theorem stableMapTransfer_lift
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p₂ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p₂ q) (schemeStack Y.scheme))
    (hC : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) =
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
      (twoFibreProductStack p₂ q).toSchPseudofunctor.comp catULift.{1})
    (hh : h = Eq.rec (motive := fun P _ => P ⟶
        (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)
      (sliceToBase ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))) hC)
    (hiM : IsSliceInclusion.{1, 0, 0, 1} (degreeStableMapProperty Y n β).fullsubcategory iM)
    (hiC : IsSliceInclusion.{1, 0, 0, 1}
      ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC)
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hπ : ∃ X' : (tautologicalCurve Y n β).1 ⟶
        (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (stableMapDMRealization Y n β).X.toSchPseudofunctor).comp catULift.{1}),
      HEq X' (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p₂ q))) ∧
      Nonempty (X' ≅ (tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM))
    (hp : ∃ X' : (tautologicalCurve Y n β).1 ⟶
        (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          C.toSchPseudofunctor).comp catULift.{1}),
      HEq X' (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p₂ q))) ∧
      Nonempty (X' ≅
        (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y n β)
          (liftStrongTrans.{1}
              ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
            markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) ≫
          liftStrongTrans.{1}
            (Eq.rec (motive := fun P _ =>
              ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
                (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P) iC hC)))
    (hon : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p₂ q iU eAbs F) :
    IsUniversalStableMapTargetAbsoluteLift Y n β p₂ q h F := by
  exact IsUniversalStableMapTargetAbsoluteLift.ofComponents
    Y n β p₂ q h F hC iM iC iU eAbs hh hiM hiC hiU heAbs hπ hp hon

end HodgeAtoms.Stack
