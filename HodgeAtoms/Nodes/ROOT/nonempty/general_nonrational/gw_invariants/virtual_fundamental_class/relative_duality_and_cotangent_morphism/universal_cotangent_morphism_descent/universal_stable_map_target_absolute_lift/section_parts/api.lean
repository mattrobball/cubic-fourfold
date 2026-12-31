module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- Unpack a single absolute universal target lift into its slice inclusions, its
fibrewise equivalence, both projection comparisons at the level of components, the
curve-stack comparison, and the target comparison. -/
theorem isUniversalStableMapTargetAbsoluteLift_unpack_parts
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs := (Over.forget S).op.toPseudofunctor
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let U₀ := (tautologicalCurve Y n β).1
    let M := (stableMapDMRealization Y n β).X
    let U := twoFibreProductStack p q
    let C₀ := (universalPrestableCurve.{0} n).over S
    let pLarge := degreeForgetfulMorphism Y n β
    let qLarge := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
      markedCurveStackLiftToFamilies n S
    let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
    ∃ (iM : M₀ ⟶ abs.comp M.toSchPseudofunctor)
      (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
      (eAbs : sliceExtension U₀ ⟶ U.toSchPseudofunctor.comp catULift.{1}),
      (∃ iM' : M₀ ⟶ abs.comp (sliceExtension M₀),
        IsSliceInclusion.{1, 0, 0, 1} M₀ iM' ∧ HEq iM iM') ∧
      IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
      (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
      (∃ α : ∀ a,
          (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app a ≅
          ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app a,
        ∀ {a b} (f : a ⟶ b),
          U₀.map f ◁ (α b).hom ≫ (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom =
            ((iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
              (α a).hom ▷ (abs.comp (M.toSchPseudofunctor.comp catULift.{1})).map f) ∧
      ∃ (hC : sliceExtension C₀ = C.toSchPseudofunctor)
        (iC : C₀ ⟶ abs.comp (sliceExtension C₀)),
        IsSliceInclusion.{1, 0, 0, 1} C₀ iC ∧
        ∃ αs : ∀ a,
            (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1}
              (TauCeti.Stack.twoFiberProduct.snd p q))).app a ≅
            ((p₀' ≫ liftStrongTrans.{1}
              (Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC hC)).app a),
          ∀ {a b} (f : a ⟶ b),
            U₀.map f ◁ (αs b).hom ≫
                ((p₀' ≫ liftStrongTrans.{1}
                  (Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC hC)).naturality f).hom =
              ((iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1}
                (TauCeti.Stack.twoFiberProduct.snd p q))).naturality f).hom ≫
                (αs a).hom ▷ (abs.comp (C.toSchPseudofunctor.comp catULift.{1})).map f := by
  obtain ⟨hC, iM, iC, iU, eAbs, -, hiM, hiC, hiU, heAbs, hπ, hp, ht⟩ := hF
  have sliceIncl_to_heq : ∀ {S : Scheme.{0}} {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      {i : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
      (hi : IsSliceInclusion.{1, 0, 0, 1} Q i),
      ∃ i' : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q),
        IsSliceInclusion.{1, 0, 0, 1} Q i' ∧ HEq i i' :=
    fun hi => ⟨_, hi, HEq.rfl⟩
  have hiM' := sliceIncl_to_heq hiM
  obtain ⟨X', hX'heq, hX'iso⟩ := strongTrans_of_eqRec_iso_aux_public hπ
  have hα := strongTrans_of_heq_iso_public (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (U₀ := (tautologicalCurve Y n β).1) hX'heq hX'iso
  obtain ⟨Xp', hXp'heq, hXp'iso⟩ := strongTrans_of_eqRec_iso_aux_public hp
  have hαp := strongTrans_of_heq_iso_public (M := C.toSchPseudofunctor)
    (U₀ := (tautologicalCurve Y n β).1) hXp'heq hXp'iso
  exact ⟨iM, iU, eAbs, hiM', hiU, heAbs, ht, hα, hC, iC, hiC, hαp⟩


end HodgeAtoms.Stack
