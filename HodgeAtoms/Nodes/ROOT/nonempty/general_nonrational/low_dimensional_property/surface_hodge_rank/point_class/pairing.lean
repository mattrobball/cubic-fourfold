module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Real
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api.cochain_representative
public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry.Chow
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- The pairing of the point class of a closed point on a smooth connected projective
surface with the complex-oriented fundamental class equals `1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.point_class.pairing"]
theorem pointClass_pairing
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2)
    (x : S.scheme) (hx : IsClosed ({x} : Set S.scheme))
    [DecidableEq S.scheme]
    (cx : ↥(cyclesOfDimension S.scheme 0))
    (hcx : (cx : AlgebraicCycle S.scheme ℤ) = Function.locallyFinsuppWithin.single x 1) :
    letI : SmoothOfRelativeDimension 2 S.over.hom := by
      have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
      rwa [hd] at h
    have hN : IsNoetherian S.scheme := inferInstance
    letI : IsLocallyNoetherian S.over.left :=
      AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
    have hft : LocallyOfFiniteType S.structureMap := inferInstance
    letI : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
    letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ S.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ S.analyticPoint)
    let η := projectiveCohomologicalClass S.over 2 0
      (TensorProduct.tmul ℤ (1 : ℚ) (cycleClass cx))
    let ηU := ((actualComplexPointSingularCohomologyULiftIso S.over ℚ 4).inv).hom η
    let jη := (complexCoefficients S.analyticPoint 4).1.1 ηU
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint S.over)) 4
      ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 4).hom jη)
      (rationalFundamentalClass 2 S.over) = 1 := by
  let : SmoothOfRelativeDimension 2 S.over.hom := by
    have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
    rwa [hd] at h
  have hN : IsNoetherian S.scheme := inferInstance
  let : IsLocallyNoetherian S.over.left :=
    AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
  have hft : LocallyOfFiniteType S.structureMap := inferInstance
  let : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
  let T := TopCat.of (ComplexPoint S.over)
  let η : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4 :=
    projectiveCohomologicalClass S.over 2 0 (TensorProduct.tmul ℤ (1 : ℚ) (cycleClass cx))
  let μ := rationalFundamentalClass 2 S.over
  have hdegree : (T.singularKronecker ℚ 4 η).hom μ = 1 := by
    obtain ⟨w, hw, hint⟩ := closedPoint_rationalIntegration_eq_one 2 S.over x hx
    have heq : w = cx := Subtype.ext (hw.trans hcx.symm)
    subst w
    let α := (cochainModelComparison ℚ T 4).inv η
    have hint' : rationalIntegration 2 S.over
        (DirectSum.of (β := fun k => Singular.Cohomology ℚ T k) 4 α) = 1 := hint
    have htrace := (rationalIntegration_degreeComponent 2 S.over α).symm.trans hint'
    have hpair := rationalHodgeTauCetiKroneckerComparison T 4 α μ
    have hη : (cochainModelComparison ℚ T 4).hom α = η :=
      ConcreteCategory.congr_hom (cochainModelComparison ℚ T 4).inv_hom_id η
    rw [hη] at hpair
    exact hpair.symm.trans htrace
  have hLift (K : Type) [Field K] :
      actualComplexPointSingularCohomologyULiftIso S.over K 4 =
        (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) 4).mapIso
          (singularCochainULiftIso K T).1 := by
    let CU := T.singularCochainComplex (ModuleCat.of K (ULift K)) K (ModuleCat.of K (ULift K))
    let C := T.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)
    let E := (singularCochainULiftIso K T).1
    apply Iso.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    obtain ⟨u, rfl⟩ := CU.moduleCat_homologyπ_surjective 4 a
    obtain ⟨v, hv, hall⟩ := actualComplexPointSingularCohomologyULiftIso_cochainRepresentative
      S.over K 4 u
    have hcycles : v = HomologicalComplex.cyclesMap E.hom 4 u := by
      apply (ModuleCat.mono_iff_injective (C.iCycles 4)).mp inferInstance
      rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      have h := hall ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk 4))) σ)
      exact h.trans ((singularCochainULiftIso K T).2 4 (CU.iCycles 4 u) σ).symm
    rw [hcycles] at hv
    exact hv.trans (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality E.hom 4) u).symm
  have hcoefficient : (complexCoefficients S.analyticPoint 4).1.1 =
      ((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 4).hom :=
    (congrArg Prod.fst (complexCoefficients S.analyticPoint 4).2.1).trans
      (congrArg ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).2.2.1 4))
  change mixedKroneckerPairing ℂ T 4 ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 4).hom
    ((complexCoefficients S.analyticPoint 4).1.1
      ((actualComplexPointSingularCohomologyULiftIso S.over ℚ 4).inv η))) μ = 1
  rw [hcoefficient, hLift ℂ, hLift ℚ]
  calc
    _ = algebraMap ℚ ℂ ((T.singularKronecker ℚ 4 η).hom μ) :=
      ChernPairing.changeQC_mixedKronecker T 4 η μ
    _ = 1 := by rw [hdegree, map_one]
end HodgeAtoms
