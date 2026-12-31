module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The degree-two truncated Euler characteristic gives the cohomology dimension identity. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology.dimension"]
theorem genusZeroCurve_cohomology_dimension_from_vanishing
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X)
    (hO0 : Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) = 1)
    (hO1 : Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1))
    (hL1 : Subsingleton (Scheme.Modules.Cohomology L.obj 1)) :
    (Module.finrank K (Scheme.Modules.Cohomology L.obj 0) : ℤ) =
      Scheme.Modules.eulerCharBelow K X L.obj 2 -
        Scheme.Modules.eulerCharBelow K X (InvertibleSheaf.trivial X).obj 2 + 1 := by
  have hO1fin :
      Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0 := by
    letI : Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) := hO1
    exact Module.finrank_zero_of_subsingleton
  have hL1fin : Module.finrank K (Scheme.Modules.Cohomology L.obj 1) = 0 := by
    letI : Subsingleton (Scheme.Modules.Cohomology L.obj 1) := hL1
    exact Module.finrank_zero_of_subsingleton
  rw [Scheme.Modules.eulerCharBelow_two, Scheme.Modules.eulerCharBelow_two,
    hL1fin, hO1fin, hO0]
  norm_num

end HodgeAtoms
