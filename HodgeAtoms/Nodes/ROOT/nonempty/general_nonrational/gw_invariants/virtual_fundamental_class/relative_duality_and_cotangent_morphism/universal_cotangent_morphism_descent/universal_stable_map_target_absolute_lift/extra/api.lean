module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- Assemble the full absolute target lift from its comparison components, with the two
projection compatibilities stated up to heterogeneous equality of strong transformations. -/
theorem IsUniversalStableMapTargetAbsoluteLift.ofComponents
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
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
      (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1})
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
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))) ∧
      Nonempty (X' ≅ (tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM))
    (hp : ∃ X' : (tautologicalCurve Y n β).1 ⟶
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
                (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P) iC hC)))
    (hon : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F) :
    IsUniversalStableMapTargetAbsoluteLift Y n β p q h F := by
  have aux : ∀ {P₁ P₂ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{1, 1}} (hP : P₁ = P₂)
      {X : (tautologicalCurve Y n β).1 ⟶ P₁} {Yt : (tautologicalCurve Y n β).1 ⟶ P₂}
      {X' : (tautologicalCurve Y n β).1 ⟶ P₂}, HEq X' X → Nonempty (X' ≅ Yt) →
      Nonempty (Eq.rec (motive := fun P _ => (tautologicalCurve Y n β).1 ⟶ P) X hP ≅ Yt) := by
    rintro _ _ rfl _ _ _ rfl ⟨e⟩
    exact ⟨e⟩
  refine ⟨hC, iM, iC, iU, eAbs, hh, hiM, hiC, hiU, heAbs, ?_, ?_, hon⟩
  · obtain ⟨X', hHEq, hIso⟩ := hπ
    exact aux _ hHEq hIso
  · obtain ⟨X', hHEq, hIso⟩ := hp
    exact aux _ hHEq hIso

/-- Unfolding characterization of the absolute-target comparison predicate on `onComparison`. -/
theorem IsUniversalStableMapTargetAbsoluteLift.onComparison_iff
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme)) :
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ↔
      let S : Scheme.{0} := Spec (.of ℂ)
      let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
        (Over.forget S).op.toPseudofunctor
      let U₀ := (tautologicalCurve Y n β).1
      let U := twoFibreProductStack p q
      let target := (schemeStack Y.scheme).toSchPseudofunctor
      have hTarget : abs.comp (target.comp catULift.{1}) = universalTargetCodomain Y :=
        comp_catULift_eq_universalTargetCodomain Y
      let leftF := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} F)
      let restrictedF : U₀ ⟶ universalTargetCodomain Y :=
        cast (congrArg (fun P => U₀ ⟶ P) hTarget) leftF
      Nonempty (restrictedF ≅ universalTargetMorphism Y n β) ∧
        ∀ (F' : StackInGroupoids.Hom U (schemeStack Y.scheme)),
          let leftF' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} F')
          (∀ T, Nonempty (leftF'.app T ≅ (universalTargetMorphism Y n β).app T)) →
          Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := U.toSchPseudofunctor) (G := (schemeStack Y.scheme).toSchPseudofunctor)) F F') := by
  rfl

end HodgeAtoms.Stack
