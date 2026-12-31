module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison_is_slice_inclusion_cast
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api

/-!
# The absolute target of the universal stable map after renaming the source stack

The source of the stable map comparison is written once as the extension of a slice stack and once
as the Deligne--Mumford realization. The absolute target lift is proved for the second form from
data for the first one.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The two ways of lifting to larger categories and restricting to the slice agree. -/
private theorem comp_comp_catULift {S : Scheme.{0}} (P : SchPseudofunctor.{0}) :
    (Over.forget S).op.toPseudofunctor.comp (P.comp catULift.{1}) =
      ((Over.forget S).op.toPseudofunctor.comp P).comp catULift.{1} := by
  dsimp only [Pseudofunctor.comp]
  congr 1
  · funext a; ext; simp; rfl
  · funext a b c f g; ext; simp; rfl

/-- A map transported along an equality of its source is the same map. -/
theorem stableMapTransfer_eqRec_heq {P₁ P₂ B' : SchPseudofunctor.{0}} (hP : P₁ = P₂)
    (p : P₁ ⟶ B') : HEq (Eq.rec (motive := fun X _ => X ⟶ B') p hP) p := by
  cases hP
  rfl

/-- Let the comparison of the universal curve with the 2-fibre product of `p` and `q` be given for
the extension of the slice stack of stable maps, and let `p₂`, `e₂` be the same data for the
Deligne--Mumford realization. Then a map of the fibre product to `Y` which is the universal stable
map on the comparison is the universal stable map with its absolute target. -/
theorem stableMapTransfer_onComparison_lift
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
    (p₂ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (e₂ : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1})
    (hp₂ : HEq p₂ p) (he₂ : HEq e₂ eAbs)
    (F : StackInGroupoids.Hom (twoFibreProductStack p₂
      (Z := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X) q)
      (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p₂
      (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
      q iU e₂ F) :
    IsUniversalStableMapTargetAbsoluteLift Y n β p₂
      (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
      q (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase F := by
  have h₁ := stableMapTransfer_e02_fst hMe p q iU eAbs p₂ e₂ hp₂ he₂ iM
    (tautologicalCurve Y n β).2 eπ hπ (comp_comp_catULift _)
  have h₂ := stableMapTransfer_e03_snd hMe p q iU eAbs p₂ e₂ hp₂ he₂ iC _ ep hp'
    (comp_comp_catULift _)
  exact stableMapTransfer_lift Y n β p₂
    (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
    q _ F rfl _ iC iU e₂ rfl
    (stableMapTransfer_isSliceInclusion_cast Y n β hMe iM hiM) hiC hiU
    (stableMapTransfer_e06_equiv hMe p q eAbs p₂ e₂ hp₂ he₂ heAbs) h₁ h₂ hF

end HodgeAtoms.Stack
