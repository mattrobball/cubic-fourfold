module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing.holomorphic_pullback_represents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing.smooth_form_excess_type_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Pullback along a morphism `f : Y ⟶ X` of separated finite-type smooth complex schemes
kills the smooth-form Hodge component `H^{r,s}(X(ℂ))` whenever `r` or `s` exceeds the complex dimension `k` of `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing"]
theorem holomorphic_pullback_type_vanishing
    (Y X : Over (Spec (CommRingCat.of ℂ)))
    (k d : ℕ) [SmoothOfRelativeDimension k Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsSeparated Y.hom] [IsSeparated X.hom]
    [QuasiCompact Y.hom] [QuasiCompact X.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)]
    (f : Y ⟶ X) (r s : ℕ) (h : k < r ∨ k < s)
    (y : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s))
    :
    letI : T2Space (ComplexPoint Y) := HodgeAtoms.separated_analytic_points_t2 Y
    letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth k Y.hom
    letI : SecondCountableTopology (ComplexPoint Y) :=
      HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable Y
    letI : LocallyCompactSpace (ComplexPoint Y) :=
      ChartedSpace.locallyCompactSpace (Fin k → ℂ) (ComplexPoint Y)
    letI : T2Space (ComplexPoint X) := HodgeAtoms.separated_analytic_points_t2 X
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
    letI : SecondCountableTopology (ComplexPoint X) :=
      HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable X
    letI : LocallyCompactSpace (ComplexPoint X) :=
      ChartedSpace.locallyCompactSpace (Fin d → ℂ) (ComplexPoint X)
    ∀ (hy : y ∈ (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 r s),
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s)).map
      (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y = 0 := by
  letI : T2Space (ComplexPoint Y) := HodgeAtoms.separated_analytic_points_t2 Y
  letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth k Y.hom
  letI : SecondCountableTopology (ComplexPoint Y) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable Y
  letI : LocallyCompactSpace (ComplexPoint Y) :=
    ChartedSpace.locallyCompactSpace (Fin k → ℂ) (ComplexPoint Y)
  letI : T2Space (ComplexPoint X) := HodgeAtoms.separated_analytic_points_t2 X
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  letI : SecondCountableTopology (ComplexPoint X) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable X
  letI : LocallyCompactSpace (ComplexPoint X) :=
    ChartedSpace.locallyCompactSpace (Fin d → ℂ) (ComplexPoint X)
  intro hy
  obtain ⟨η, hT, hZ, hcl⟩ := exists_form_of_mem_hodge (ComplexPoint X) r s y hy
  obtain ⟨ξ, hTξ, hZξ, hξ⟩ := holomorphic_pullback_represents Y X k d f r s η hT hZ
  have hfin : Module.finrank ℂ (Fin k → ℂ) = k := by simp
  have hξ0 : ξ = 0 := smooth_form_excess_type_zero (ComplexPoint Y) r s (hfin.symm ▸ h) ξ hTξ
  rw [← hcl, ← hξ]
  exact (congrArg (HodgeAtoms.deRhamClassMap (E := Fin k → ℂ) (ComplexPoint Y) (r + s))
    (Subtype.ext hξ0)).trans (LinearMap.map_zero _)

end HodgeAtoms
