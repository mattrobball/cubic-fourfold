module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.point_count_algHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.coordRing_etale_transport

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The residue-field fiber of a finite flat morphism with as many complex points as its rank is
étale. -/
@[blueprint "finite_flat_case_fiber_etale"]
theorem finite_flat_case_fiber_etale
    (A B : Over (Spec (CommRingCat.of ℂ)))
    (g : A ⟶ B) (e : ℕ)
    (y : ComplexPoint B)
    (hcard : Nat.card {x : ComplexPoint A // Point.map g x = y} = e)
    (V : B.left.Opens) (hyV : y.underlying ∈ V)
    (hfinite : IsFinite (g.left ∣_ V)) (hflat : Flat (g.left ∣_ V))
    (hrank : (g.left ∣_ V).finrank ⟨y.underlying, hyV⟩ = e) :
    Etale ((g.left ∣_ V).fiberToSpecResidueField ⟨y.underlying, hyV⟩) := by
  -- Transport the count along the residue-field embedding induced by y.
  have hcount := (card_complexPoints_over_eq_card_algHom A B g y V hyV hfinite e hcard).1
  exact fiber_etale_of_coordRing_etale A B g y V hyV e hfinite hflat hrank _ hcount

end HodgeAtoms
