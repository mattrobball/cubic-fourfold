module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_generic_rank.rank_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_generic_rank.generic_point_rank

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A finite flat restriction over an integral base has rank its generic degree. -/
@[blueprint "finite_flat_generic_rank"]
theorem finite_flat_generic_rank
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral A.left] [IsIntegral B.left]
    (g : A ⟶ B) [IsDominant g.left]
    (e : ℕ)
    (he : finiteFunctionFieldExtensionAlongMorphism ℂ g.left = some e)
    (y : ComplexPoint B)
    (V : B.left.Opens) (hyV : y.underlying ∈ V)
    (hfinite : IsFinite (g.left ∣_ V))
    (hflat : Flat (g.left ∣_ V)) :
    (g.left ∣_ V).finrank ⟨y.underlying, hyV⟩ = e := by
  have hη : genericPoint B.left ∈ V :=
    ((genericPoint_spec B.left).mem_open_set_iff V.isOpen).mpr ⟨y.underlying, trivial, hyV⟩
  have := hfinite
  have := hflat
  have hsp : (⟨genericPoint B.left, hη⟩ : V) ⤳ ⟨y.underlying, hyV⟩ :=
    (subtype_specializes_iff _ _).mpr (genericPoint_specializes _)
  rw [← finite_flat_rank_eq_of_specializes (g.left ∣_ V) hsp]
  exact finite_flat_generic_point_rank A B g e he V hη hfinite hflat

end HodgeAtoms
