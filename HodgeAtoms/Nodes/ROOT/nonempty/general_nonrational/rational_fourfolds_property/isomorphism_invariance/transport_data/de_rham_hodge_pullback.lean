module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing.holomorphic_pullback_represents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Pullback along a morphism of separated finite-type smooth complex schemes preserves
the smooth-form de Rham Hodge components `H^{r,s}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.de_rham_hodge_pullback"]
theorem holomorphic_pullback_mem_deRhamHodge
    (W₁ W₂ : Over (Spec (CommRingCat.of ℂ)))
    (k₁ k₂ : ℕ) [SmoothOfRelativeDimension k₁ W₁.hom] [SmoothOfRelativeDimension k₂ W₂.hom]
    [IsManifold 𝓘(ℝ, Fin k₁ → ℂ) ∞ (ComplexPoint W₁)]
    [IsSeparated W₁.hom] [IsSeparated W₂.hom]
    [QuasiCompact W₁.hom] [QuasiCompact W₂.hom]
    [IsManifold 𝓘(ℝ, Fin k₂ → ℂ) ∞ (ComplexPoint W₂)]
    (f : W₁ ⟶ W₂) (r s : ℕ)
    (y : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s)).obj
      (Opposite.op (TopCat.of (ComplexPoint W₂))))
    :
    letI : T2Space (ComplexPoint W₁) := HodgeAtoms.separated_analytic_points_t2 W₁
    letI : Smooth W₁.hom := SmoothOfRelativeDimension.smooth k₁ W₁.hom
    letI : SecondCountableTopology (ComplexPoint W₁) :=
      HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable W₁
    letI : LocallyCompactSpace (ComplexPoint W₁) :=
      ChartedSpace.locallyCompactSpace (Fin k₁ → ℂ) (ComplexPoint W₁)
    letI : T2Space (ComplexPoint W₂) := HodgeAtoms.separated_analytic_points_t2 W₂
    letI : Smooth W₂.hom := SmoothOfRelativeDimension.smooth k₂ W₂.hom
    letI : SecondCountableTopology (ComplexPoint W₂) :=
      HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable W₂
    letI : LocallyCompactSpace (ComplexPoint W₂) :=
      ChartedSpace.locallyCompactSpace (Fin k₂ → ℂ) (ComplexPoint W₂)
    ∀ (hy : y ∈ (deRhamClass (E := Fin k₂ → ℂ) (ComplexPoint W₂)).2 r s),
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s)).map
      (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y ∈
      (deRhamClass (E := Fin k₁ → ℂ) (ComplexPoint W₁)).2 r s := by
  letI : T2Space (ComplexPoint W₁) := HodgeAtoms.separated_analytic_points_t2 W₁
  letI : Smooth W₁.hom := SmoothOfRelativeDimension.smooth k₁ W₁.hom
  letI : SecondCountableTopology (ComplexPoint W₁) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable W₁
  letI : LocallyCompactSpace (ComplexPoint W₁) :=
    ChartedSpace.locallyCompactSpace (Fin k₁ → ℂ) (ComplexPoint W₁)
  letI : T2Space (ComplexPoint W₂) := HodgeAtoms.separated_analytic_points_t2 W₂
  letI : Smooth W₂.hom := SmoothOfRelativeDimension.smooth k₂ W₂.hom
  letI : SecondCountableTopology (ComplexPoint W₂) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable W₂
  letI : LocallyCompactSpace (ComplexPoint W₂) :=
    ChartedSpace.locallyCompactSpace (Fin k₂ → ℂ) (ComplexPoint W₂)
  intro hy
  exact
    (exists_form_of_mem_hodge (E := Fin k₂ → ℂ) (ComplexPoint W₂) r s y hy).elim fun η h1 =>
      h1.elim fun hT h2 =>
      h2.elim fun hZ hcl =>
      (holomorphic_pullback_represents W₁ W₂ k₁ k₂ f r s η hT hZ).elim fun ξ h3 =>
      h3.elim fun hTξ h4 =>
      h4.elim fun hZξ hξ =>
      let hEq : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s)).map
          (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y =
          HodgeAtoms.deRhamClassMap (E := Fin k₁ → ℂ) (ComplexPoint W₁) (r + s) ⟨ξ, hZξ⟩ :=
        (congrArg _ hcl.symm).trans hξ.symm
      hEq.symm ▸ deRhamClass_mem_hodge (E := Fin k₁ → ℂ) (ComplexPoint W₁) r s ξ hTξ hZξ

end HodgeAtoms
