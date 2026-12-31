module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.fiber_etale_of_point_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.neighborhood_of_etale_fiber

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A finite flat finitely presented neighborhood of the target with generic rank equal to the number of distinct
complex points in the fiber is étale near each point of that fiber. -/
@[blueprint "fiber_etale_finite_flat_case"]
theorem fiber_etale_finite_flat_case
    (A B : Over (Spec (CommRingCat.of ℂ)))
    (g : A ⟶ B) (e : ℕ)
    (y : ComplexPoint B)
    (hcard : Nat.card {x : ComplexPoint A // Point.map g x = y} = e)
    (V : B.left.Opens) (hyV : y.underlying ∈ V)
    (hfinite : IsFinite (g.left ∣_ V)) (hflat : Flat (g.left ∣_ V))
    (hlfp : LocallyOfFinitePresentation (g.left ∣_ V))
    (hrank : (g.left ∣_ V).finrank ⟨y.underlying, hyV⟩ = e)
    (x : ComplexPoint A) (hx : Point.map g x = y) :
    ∃ U : A.left.Opens, x.underlying ∈ U ∧ Etale (U.ι ≫ g.left) := by
  have h_fiber :
      Etale ((g.left ∣_ V).fiberToSpecResidueField ⟨y.underlying, hyV⟩) :=
    finite_flat_case_fiber_etale A B g e y hcard V hyV hfinite hflat hrank
  exact finite_flat_case_etale_neighborhood_from_fiber A B g y V hyV hfinite hflat hlfp h_fiber
    x hx

end HodgeAtoms
