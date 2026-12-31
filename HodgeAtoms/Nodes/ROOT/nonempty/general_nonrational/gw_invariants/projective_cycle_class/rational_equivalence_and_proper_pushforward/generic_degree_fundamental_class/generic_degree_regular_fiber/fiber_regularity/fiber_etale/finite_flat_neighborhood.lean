module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_complex_fiber_local_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_smooth_equal_dim_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_generic_rank

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Near a finite complex fiber of a proper dominant generically finite map between smooth
equidimensional varieties, the map is finite flat of rank its generic degree. -/
@[blueprint "fiber_etale_finite_flat_neighborhood"]
theorem fiber_etale_finite_flat_neighborhood
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral A.left] [AlgebraicGeometry.IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    [IsProjective A.hom] [IsProjective B.hom]
    (g : A ⟶ B) [IsDominant g.left] (e : ℕ)
    (he : finiteFunctionFieldExtensionAlongMorphism ℂ g.left = some e)
    (y : ComplexPoint B)
    (hfin : Finite {x : ComplexPoint A // Point.map g x = y}) :
    ∃ V : B.left.Opens, ∃ hyV : y.underlying ∈ V,
      IsFinite (g.left ∣_ V) ∧ Flat (g.left ∣_ V) ∧
      (g.left ∣_ V).finrank ⟨y.underlying, hyV⟩ = e := by
  obtain ⟨V, hyV, hfinite⟩ := finite_complex_fiber_local_finite A B g y hfin
  have hflat : Flat (g.left ∣_ V) :=
    finite_smooth_equal_dim_flat k A B g V hfinite
  have hrank : (g.left ∣_ V).finrank ⟨y.underlying, hyV⟩ = e :=
    finite_flat_generic_rank A B g e he y V hyV hfinite hflat
  exact ⟨V, hyV, hfinite, hflat, hrank⟩

end HodgeAtoms
