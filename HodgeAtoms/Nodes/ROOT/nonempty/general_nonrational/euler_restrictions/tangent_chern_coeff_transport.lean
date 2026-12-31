module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Real
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- Coefficient transport: `complexIntegralClass` equals the rational route
(`integralToRationalCohomology`, then the inverse of the Betti cochain
comparison from Tau Ceti to HodgeConjecture Q-cohomology, then the inverse
ULift-coefficient iso, then `complexCoefficients`, then `homologyMapIso`). -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_coeff_transport"]
theorem tangent_chern_coeff_transport (Y : SmoothProjectiveComplexVariety)
    (a : AlgebraicTopology.Singular.Cohomology ℤ
      (TopCat.of (ComplexPoint Y.over)) 2) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    complexIntegralClass T 2 a =
    (HomologicalComplex.homologyMapIso
      (singularCochainULiftIso ℂ T).1 2).hom
      ((complexCoefficients (ComplexPoint Y.over) 2).1.1
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
          ((cochainModelComparison ℚ T 2).hom (integralToRationalCohomology T 2 a)))) := by
  intro T
  have hq : (cochainModelComparison ℚ T 2).hom (integralToRationalCohomology T 2 a) =
      (integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom a) := by
    rw [integralToRationalCohomology_apply]
    exact (cochainModelComparison ℚ T 2).toLinearEquiv.apply_symm_apply _
  rw [hq, actualComplexPointSingularCohomologyULiftIso_eq_mapIso,
    complexIntegralClass.eq_def, (complexCoefficients (ComplexPoint Y.over) 2).2.1] <;>
    exact Eq.refl _

end HodgeAtoms
