module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.closed_immersion_topology.affine_closed_subscheme_complex_points

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold

/-- A closed immersion of finite-type complex schemes gives a closed embedding on analytic
complex points. Its image consists exactly of the points whose underlying scheme point lies in
the range of the closed immersion, equivalently whose Spec ℂ morphism factors through the
closed subscheme. On every affine open, that image is the common zero locus of any finite
generating list for the restricted ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.closed_immersion_topology"]
theorem closed_immersion_topology
    {Y W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (i : W ⟶ Y) [IsClosedImmersion i.left] :
    IsClosedEmbedding (Point.map i : ComplexPoint W → ComplexPoint Y) ∧
      Set.range (Point.map i) =
        {z : ComplexPoint Y | z.underlying ∈ Set.range i.left} ∧
      ∀ (U : Y.left.affineOpens) (r : ℕ)
        (h : Fin r → Γ((ComplexPoint.openScheme Y U.1).left, ⊤)),
        let V : Over (Spec ↧ℂ) :=
          Over.mk (pullback.fst U.1.ι i.left ≫ U.1.ι ≫ Y.hom)
        let q : V ⟶ ComplexPoint.openScheme Y U.1 :=
          Over.homMk (pullback.fst U.1.ι i.left) (by
            change pullback.fst U.1.ι i.left ≫ U.1.ι ≫ Y.hom = _
            rfl)
        Ideal.span (Set.range h) =
            q.left.ker.ideal ⟨⊤, @isAffineOpen_top (ComplexPoint.openScheme Y U.1).left
              (by change IsAffine U.1; exact U.2)⟩ →
          Set.range (Point.map q) =
            {z : ComplexPoint (ComplexPoint.openScheme Y U.1) |
              ∀ k : Fin r,
                (Scheme.ΓSpecIso ↧ℂ).hom (z.left.appTop (h k)) = 0} := by
  refine ⟨ComplexPoint.isClosedEmbedding_map_of_closedImmersion i,
    ComplexPoint.range_map_of_closedImmersion i, ?_⟩
  intro U r h V q hgen
  have h_affine : IsAffine (ComplexPoint.openScheme Y U.1).left := by
    change IsAffine U.1
    exact U.2
  have h_open : IsOpenImmersion (ComplexPoint.openInclusion Y U.1).left := by
    change IsOpenImmersion U.1.ι
    infer_instance
  exact @HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.closed_immersion_topology.affine_closed_subscheme_complex_points
    Y W (ComplexPoint.openScheme Y U.1) (inferInstance) (inferInstance) i (inferInstance)
    (ComplexPoint.openInclusion Y U.1) h_open h_affine r h hgen

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold
