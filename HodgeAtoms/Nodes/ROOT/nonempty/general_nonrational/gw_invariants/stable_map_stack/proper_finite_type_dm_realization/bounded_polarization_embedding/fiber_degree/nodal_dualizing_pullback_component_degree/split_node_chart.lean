module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Algebra.MvPolynomial.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- An étale chart of a curve `D` over a field `K` presented as the hypersurface `u v = 0` in an
étale scheme over the affine plane: `chartRing = ambientRing / (u v)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart"]
structure SplitNodeChart {K : Type u} [Field K] {D : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) where
  /-- The coordinate ring of the ambient smooth surface. -/
  ambientRing : Type u
  [ambientCommRing : CommRing ambientRing]
  [ambientAlgebra : Algebra (MvPolynomial (Fin 2) K) ambientRing]
  [ambientEtale : Algebra.Etale (MvPolynomial (Fin 2) K) ambientRing]
  /-- The coordinate ring of the chart. -/
  chartRing : Type u
  [chartCommRing : CommRing chartRing]
  /-- The restriction of functions from the surface to the chart. -/
  restrict : ambientRing →+* chartRing
  restrict_surjective : Function.Surjective restrict
  ker_restrict : RingHom.ker restrict = Ideal.span
    {(algebraMap (MvPolynomial (Fin 2) K) ambientRing (MvPolynomial.X 0 * MvPolynomial.X 1))}
  /-- The étale map to the curve. -/
  toCurve : Spec (CommRingCat.of chartRing) ⟶ D
  [etale_toCurve : Etale toCurve]
  toCurve_comp : toCurve ≫ ρ = Spec.map (CommRingCat.ofHom restrict) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) K) ambientRing)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K)))

attribute [instance] SplitNodeChart.ambientCommRing SplitNodeChart.ambientAlgebra
  SplitNodeChart.ambientEtale SplitNodeChart.chartCommRing SplitNodeChart.etale_toCurve

end HodgeAtoms
