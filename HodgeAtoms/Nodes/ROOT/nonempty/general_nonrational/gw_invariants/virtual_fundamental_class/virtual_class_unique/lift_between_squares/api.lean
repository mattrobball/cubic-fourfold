module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.universal_lift_self_equivalence_rho.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_equivalence_descent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.universal_lift_helpers.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false



/-- Record the slice structure map and the two projection comparisons of one lift,
keeping the moduli inclusion separate from its slice model. -/
theorem universal_lift_slice_data
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) :
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  letI := degreeStableMapProperty_isClosed Y n β
  let C₀ := (universalPrestableCurve.{0} n).over S
  let U₀ := (tautologicalCurve Y n β).1
  let pLarge := degreeForgetfulMorphism Y n β
  let qLarge := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
    markedCurveStackLiftToFamilies n S
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let M := (stableMapDMRealization Y n β).X
  ∃ (hC : sliceExtension C₀ = C.toSchPseudofunctor)
    (iM : M₀ ⟶ abs.comp M.toSchPseudofunctor)
    (iC : C₀ ⟶ abs.comp (sliceExtension C₀))
    (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
    (eAbs : sliceExtension U₀ ⟶ (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1}),
    h = Eq.rec (motive := fun P _ => P ⟶ (schemeStack S).toSchPseudofunctor)
      (sliceToBase C₀) hC ∧
    (∃ iM' : M₀ ⟶ abs.comp (sliceExtension M₀),
      IsSliceInclusion.{1, 0, 0, 1} M₀ iM' ∧ HEq iM iM') ∧
    IsSliceInclusion.{1, 0, 0, 1} C₀ iC ∧
    IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
    (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
    (∃ X : U₀ ⟶ (abs.comp M.toSchPseudofunctor).comp catULift.{1},
      HEq X (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))) ∧
      Nonempty (X ≅ (tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM)) ∧
    Nonempty (Eq.rec (motive := fun P _ => U₀ ⟶ P)
      (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q)))
      (abs_comp_comp_catULift_eq S C.toSchPseudofunctor) ≅
        p₀' ≫ liftStrongTrans.{1} (Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC hC)) ∧
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F := by
  obtain ⟨hC, iM, iC, iU, eAbs, hh, hiM, hiC, hiU, he, hπ, hp, ht⟩ := hF
  have pack {S : Scheme.{0}} {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      {i : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
      (hi : IsSliceInclusion.{1, 0, 0, 1} Q i) :
      ∃ i' : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q),
        IsSliceInclusion.{1, 0, 0, 1} Q i' ∧ HEq i i' := ⟨i, hi, HEq.rfl⟩
  have hi := pack hiM
  have hfst := strongTrans_of_eqRec_iso_aux_public hπ
  exact ⟨hC, iM, iC, iU, eAbs, hh, hi, hiC, hiU, he, hfst, hp, ht⟩

/-- A projected map on an extended slice is determined up to isomorphism by a
comparison on the slice, allowing heterogeneous identifications of the two models. -/
theorem sliceProjectionIso_of_models
    {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {M : SchPseudofunctor.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (π₀ : U₀ ⟶ M₀.comp catULift.{1})
    (hm : sliceExtension M₀ = M)
    (F₁ F₂ : sliceExtension U₀ ⟶ M.comp catULift.{1})
    (i₁ i₂ : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp M)
    {j₁ j₂ : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀)}
    (hj₁ : IsSliceInclusion.{1, 0, 1, 1} U₀ j₁)
    (hj₂ : IsSliceInclusion.{1, 0, 1, 1} U₀ j₂)
    (hi₁ : ∃ i : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀),
      IsSliceInclusion.{1, 0, 0, 1} M₀ i ∧ HEq i₁ i)
    (hi₂ : ∃ i : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀),
      IsSliceInclusion.{1, 0, 0, 1} M₀ i ∧ HEq i₂ i)
    (h₁ : ∃ X : U₀ ⟶ ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1},
      HEq X (j₁ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft F₁) ∧
      Nonempty (X ≅ π₀ ≫ liftStrongTrans.{1} i₁))
    (h₂ : ∃ X : U₀ ⟶ ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1},
      HEq X (j₂ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft F₂) ∧
      Nonempty (X ≅ π₀ ≫ liftStrongTrans.{1} i₂)) :
    Nonempty (F₁ ≅ F₂) := by
  obtain ⟨i, hi, ei⟩ := hi₁
  obtain ⟨k, hk, ek⟩ := hi₂
  obtain ⟨e⟩ := isoOfHEq_public hm ei ek (isoOfIsSliceInclusion hi hk)
  obtain ⟨_, hx, ax⟩ := h₁
  obtain ⟨_, hy, ay⟩ := h₂
  obtain ⟨α, ha⟩ := strongTrans_of_heq_iso_public (M := M) (U₀ := U₀) hx ax
  obtain ⟨β, hb⟩ := strongTrans_of_heq_iso_public (M := M) (U₀ := U₀) hy ay
  exact universal_lift_projection_iso π₀ e hj₁ hj₂ α ha β hb

/-- The two comparisons out of the tautological curve can be chosen with all three
lifted maps identified at once, even when the comparison squares are different. -/
theorem universal_lift_common_comparisons
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q' : StackInGroupoids.Hom C B)
    (h' : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F' : StackInGroupoids.Hom (twoFibreProductStack p' q') (schemeStack Y.scheme))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hF' : IsUniversalStableMapTargetAbsoluteLift Y n β p' q' h' F') :
    ∃ (eAbs₁ : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1})
      (eAbs₂ : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (twoFibreProductStack p' q').toSchPseudofunctor.comp catULift.{1}),
      (∀ T : Scheme.{0}, (eAbs₁.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      (∀ T : Scheme.{0}, (eAbs₂.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q) ≅
        eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' q')) ∧
      Nonempty (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q) ≅
        eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p' q')) ∧
      Nonempty (eAbs₁ ≫ liftStrongTrans.{1} F ≅ eAbs₂ ≫ liftStrongTrans.{1} F') := by
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  letI := degreeStableMapProperty_isClosed Y n β
  let C₀ := (universalPrestableCurve.{0} n).over S
  let U₀ := (tautologicalCurve Y n β).1
  let pLarge := degreeForgetfulMorphism Y n β
  let qLarge := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
    markedCurveStackLiftToFamilies n S
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
  obtain ⟨hC₁, iM₁, iC₁, iU₁, eAbs₁, _, hiM₁, hiC₁, hiU₁, heAbs₁, hπ₁, hp₁, ht₁⟩ :=
    universal_lift_slice_data Y n β p q h F hF
  obtain ⟨hC₂, iM₂, iC₂, iU₂, eAbs₂, _, hiM₂, hiC₂, hiU₂, heAbs₂, hπ₂, hp₂, ht₂⟩ :=
    universal_lift_slice_data Y n β p' q' h' F' hF'
  let iC₁' : C₀ ⟶ abs.comp C.toSchPseudofunctor :=
    Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC₁ hC₁
  let iC₂' : C₀ ⟶ abs.comp C.toSchPseudofunctor :=
    Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC₂ hC₂
  have hρ := sliceProjectionIso_of_models (M₀ := C₀) (U₀ := U₀)
    (M := C.toSchPseudofunctor) p₀' hC₁
    (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))
    (eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p' q'))
    iC₁' iC₂' hiU₁ hiU₂
    ⟨iC₁, hiC₁, eqRec_heq (φ := fun P => C₀ ⟶ abs.comp P) hC₁ iC₁⟩
    ⟨iC₂, hiC₂, eqRec_heq (φ := fun P => C₀ ⟶ abs.comp P) hC₂ iC₂⟩
    (strongTrans_of_eqRec_iso_aux_public hp₁) (strongTrans_of_eqRec_iso_aux_public hp₂)
  have hproj := sliceProjectionIso_of_models
    (M₀ := (degreeStableMapProperty Y n β).fullsubcategory) (U₀ := U₀)
    (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (tautologicalCurve Y n β).2 (degreeForgetfulMorphism_realization Y n β).symm
    (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))
    (eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' q'))
    iM₁ iM₂ hiU₁ hiU₂ hiM₁ hiM₂ hπ₁ hπ₂
  let eIU := isoOfIsSliceInclusion hiU₁ hiU₂
  obtain ⟨η⟩ := onComparison_target_iso_public Y n β p q F p' q' F' iU₁ eAbs₁ iU₂ eAbs₂ ht₁ ht₂
  have htarget : Nonempty
      (eAbs₁ ≫ liftStrongTrans.{1} F ≅ eAbs₂ ≫ liftStrongTrans.{1} F') :=
    ⟨strongTransIsoOfSliceRestriction hiU₁ (η ≪≫ Bicategory.whiskerRightIso eIU.symm
      (abs.whiskerLeft (eAbs₂ ≫ liftStrongTrans.{1} F')))⟩
  exact ⟨eAbs₁, eAbs₂, heAbs₁, heAbs₂, hproj, hρ, htarget⟩

/-- The equivalence between two universal curves simultaneously respects the maps
to the stable-map stack, to the universal prestable curve, and to the target. -/
theorem universal_lift_equivalence_both_projections
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q' : StackInGroupoids.Hom C B)
    (h' : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F' : StackInGroupoids.Hom (twoFibreProductStack p' q') (schemeStack Y.scheme))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hF' : IsUniversalStableMapTargetAbsoluteLift Y n β p' q' h' F') :
    ∃ theta : StackInGroupoids.Hom (twoFibreProductStack p q) (twoFibreProductStack p' q'),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (theta.app T).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
        (theta.vcomp (TauCeti.Stack.twoFiberProduct.fst p' q'))
        (TauCeti.Stack.twoFiberProduct.fst p q)) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := C.toSchPseudofunctor))
        (theta.vcomp (TauCeti.Stack.twoFiberProduct.snd p' q'))
        (TauCeti.Stack.twoFiberProduct.snd p q)) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := (schemeStack Y.scheme).toSchPseudofunctor))
        (theta.vcomp F') F) := by
  obtain ⟨eAbs₁, eAbs₂, heAbs₁, heAbs₂, hproj, hρ, htarget⟩ :=
    universal_lift_common_comparisons Y n β p q p' q' h' h F' F hF hF'
  have he₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eAbs₁.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    cases T with
    | op T => exact heAbs₁ T
  have he₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eAbs₂.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    cases T with
    | op T => exact heAbs₂ T
  obtain ⟨theta, hEq, _hcomp, hcancel⟩ :=
    lift_equivalence_descent eAbs₁ eAbs₂ he₁ he₂
  refine ⟨theta, hEq, ?_, ?_, ?_⟩
  · exact hcancel (TauCeti.Stack.twoFiberProduct.fst p q)
      (TauCeti.Stack.twoFiberProduct.fst p' q') hproj
  · exact hcancel (TauCeti.Stack.twoFiberProduct.snd p q)
      (TauCeti.Stack.twoFiberProduct.snd p' q') hρ
  · exact hcancel F F' htarget

end HodgeAtoms.Stack
