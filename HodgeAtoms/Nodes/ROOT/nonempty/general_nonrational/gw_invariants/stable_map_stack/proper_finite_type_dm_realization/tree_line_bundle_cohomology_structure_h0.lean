module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- For an algebraically closed field K and a prestable curve over Spec K, the degree-zero
sheaf cohomology of its structure sheaf is one-dimensional over K. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology.structure_h0"]
theorem genusZeroCurve_structure_sheaf_h0_rank_one
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] :
    Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 := by
  have : GeometricallyReduced (X ↘ Spec (.of K)) :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := X ↘ Spec (.of K))).geometricallyReduced
  exact (finrank_cohomology_zero_trivial_eq_one_iff_bijective K (X := X)).mpr
    (X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected K)

end HodgeAtoms
