module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle
import HodgeAtoms.Blueprint.Attr

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology Limits
open scoped DirectSum

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The fixed-homology-class rational descendant correlator and its sum over the
represented homology classes in a given effective numerical class. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators"]
noncomputable def descendantCorrelators
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ) :
    let H := ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over) →
      (Fin n → H) → ℚ) ×
    (effectiveNumericalCurveClasses Y.structureMap → (Fin n → H) → ℚ) := by
  classical
  let H := ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
  let fixedClass
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
      (Fin n → H) → ℚ := by
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    let D : ℤ := (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β +
      (n : ℤ) - 3
    let cycleDimension : ℤ := D - ∑ i, (b i : ℤ)
    match hdim : cycleDimension with
    | .negSucc _ => exact fun _ => 0
    | .ofNat k =>
        let Yn := schemePower Y.over n
        have hYnProps := private_decl% (schemePower_projective_integral Y n)
        letI : AlgebraicGeometry.IsIntegral Yn.left := hYnProps.1
        letI : IsLocallyNoetherian Yn.left := hYnProps.2.1
        letI : IsProjective Yn.hom := hYnProps.2.2.1
        letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
        letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
        letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
        letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
        letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
        let TY : TopCat := TopCat.of (ComplexPoint Y.over)
        let TYn : TopCat := TopCat.of (ComplexPoint Yn)
        let projTop : Fin n → (TYn ⟶ TY) := fun i =>
          complexAnalytification.map
            (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
              (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i))
        let extProd := externalCupProduct ℚ n projTop
        let B : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint Yn)) (2 * k) := by
          simpa only [hdim] using
            (projectiveCycleClass Yn cycleDimension (descendantEvaluationCycle Y n β b))
        let comp2d :
            (⨁ r : ℕ, ↥(TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) →ₗ[ℚ]
              ↥(TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k)) :=
          DirectSum.component ℚ ℕ
            (fun r => ↥(TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * k)
        exact fun α => mixedKroneckerPairing ℚ TYn (2 * k) (comp2d (extProd α)) B
  exact ⟨fixedClass, fun a α =>
    ∑ β ∈ (private_decl% (representedStableMapHomologyClasses_finite Y a)).toFinset, fixedClass β α⟩

end HodgeAtoms
