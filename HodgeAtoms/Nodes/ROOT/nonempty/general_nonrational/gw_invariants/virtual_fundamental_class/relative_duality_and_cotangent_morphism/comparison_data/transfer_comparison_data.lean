module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison_base_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison_cast_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api

/-!
# The comparison data of the universal curve for the Deligne--Mumford realization

The comparison of the universal curve with the 2-fibre product is given for the extension of the
slice stack of stable maps; here all its properties are carried over at once to the
Deligne--Mumford realization of that stack.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Let the comparison of the universal curve with the 2-fibre product of `p` and `q` be given for
the extension of the slice stack of stable maps, and let `p₂`, `e₂` be the same data for the
Deligne--Mumford realization. Then `p₂` is representable, its square is cartesian on objects, `e₂`
is an equivalence on every scheme, a map to `Y` which is the universal stable map on the comparison
is the universal stable map with its absolute target, and the comparison is over the base. -/
theorem stableMapTransfer_comparison_data
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B : StackInGroupoids.{0}}
    (hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩))
    (hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (hMe : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory =
      (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (p : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory ⟶ B.toSchPseudofunctor)
    (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      B.toSchPseudofunctor)
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory))
    (iC : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hiM : IsSliceInclusion.{1, 0, 0, 1} (degreeStableMapProperty Y n β).fullsubcategory iM)
    (hiC : IsSliceInclusion.{1, 0, 0, 1}
      ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC)
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (eπ : ∀ T, (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app T ≅
        ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app T)
    (hπ : ∀ {a b} (f : a ⟶ b),
      (tautologicalCurve Y n β).1.map f ◁ (eπ b).hom ≫
          (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom =
        ((iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
        (eπ a).hom ▷ (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)).comp
            catULift.{1}).map f)
    (ep : ∀ T, (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).app T ≅
        ((TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y n β)
          (liftStrongTrans.{1}
              ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
            markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) ≫ liftStrongTrans.{1} iC).app T)
    (hp' : ∀ {a b} (f : a ⟶ b),
      (tautologicalCurve Y n β).1.map f ◁ (ep b).hom ≫
          (((TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y n β)
            (liftStrongTrans.{1}
                ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
              markedCurveStackLiftToFamilies n (Spec (.of ℂ)))) ≫
                liftStrongTrans.{1} iC).naturality f).hom =
        ((iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).naturality f).hom ≫
        (ep a).hom ▷ (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))).comp
            catULift.{1}).map f)
    (hRep : IsRepresentableWith (fun _ _ _ => True) p)
    (hCart : twoFibreProductObjectwiseCartesian p q)
    (p₂ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (e₂ : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1})
    (hp₂ : HEq p₂ p) (he₂ : HEq e₂ eAbs)
    :
    IsRepresentableWith (fun _ _ _ => True) p₂ ∧
    twoFibreProductObjectwiseCartesian p₂ q ∧
    (∀ T : Scheme.{0}, (e₂.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
    (∀ F : StackInGroupoids.Hom (twoFibreProductStack p₂ (Z := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X) q) (schemeStack Y.scheme),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p₂ (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X) q iU e₂ F →
      IsUniversalStableMapTargetAbsoluteLift Y n β p₂ (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X) q (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase F) ∧
    ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
      (((StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase.app ⟨op T.left⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.snd p₂ q).app ⟨op T.left⟩).toFunctor.obj
          ((e₂.app ⟨op T.left⟩).toFunctor.obj
            ((iU.app ⟨op T⟩).toFunctor.obj x)))).down.as = T.hom :=
  ⟨stableMapTransfer_e04_rep (S := Spec (.of ℂ)) hMe p p₂ hp₂ hRep,
    stableMapTransfer_e05_cart (S := Spec (.of ℂ)) hMe p q p₂ hp₂ hCart,
    stableMapTransfer_e06_equiv hMe p q eAbs p₂ e₂ hp₂ he₂ heAbs,
    stableMapTransfer_onComparison_lift Y n β hCG hCS hMe p q iM iC iU eAbs hiM hiC hiU heAbs
      eπ hπ ep hp' p₂ e₂ hp₂ he₂,
    stableMapTransfer_base_point hMe p q iU eAbs p₂ e₂ hp₂ he₂ iC _ hiC ep⟩

end HodgeAtoms.Stack
