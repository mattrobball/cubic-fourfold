module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.ImmersionClosedness
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A scheme proper over a base `S` with an `S`-immersion into `ℙⁿ_S` is projective over `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_analytic_points_compact.proper_compactness_cover_descent.proper_quasi_projective_is_projective"]
theorem proper_quasi_projective_is_projective
    {S : Scheme.{u}} (T : Over S) (hT : IsProper T.hom)
    (n : ℕ) (j : T.left ⟶ ℙ(Fin (n + 1); S))
    (hj : IsImmersion j)
    (hbase : j ≫ ProjectiveSpace.toBase (Fin (n + 1)) S = T.hom) :
    IsProjective T.hom := by
  have hclosed : IsClosed (Set.range j.base) :=
    Stacks.AlgebraicGeometry.isClosed_range_of_universallyClosed_of_isSeparated j
      (ProjectiveSpace.toBase (Fin (n + 1)) S) T.hom hbase
  have _ : IsClosedImmersion j :=
    (Stacks.AlgebraicGeometry.isClosedImmersion_iff_isClosed_range j).mpr hclosed
  exact ⟨⟨⟨n, j, hbase⟩⟩⟩

end HodgeAtoms
