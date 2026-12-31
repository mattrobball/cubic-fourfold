module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2

@[expose] public section

open AlgebraicGeometry CategoryTheory

/-- For a separated complex scheme of finite type and any clopen open subscheme,
the analytification of that open subscheme is Hausdorff. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child2.child1"]
theorem complexPoint_openScheme_t2_of_separated
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.QuasiCompact Y.hom]
    (hSeparated : Scheme.IsSeparated Y.left)
    (U : Y.left.Opens) (hU : IsClopen U.carrier) :
    T2Space (ComplexPoint (ComplexPoint.openScheme Y U)) := by
  let : Scheme.IsSeparated Y.left := hSeparated
  have : IsSeparated (U.ι ≫ Y.hom) := inferInstance
  exact @HodgeAtoms.separated_analytic_points_t2 (ComplexPoint.openScheme Y U)
    (inferInstanceAs (IsSeparated (U.ι ≫ Y.hom)))
