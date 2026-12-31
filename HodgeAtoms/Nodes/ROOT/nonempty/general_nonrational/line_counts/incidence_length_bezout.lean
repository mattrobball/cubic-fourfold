module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_length_bezout_length_eq_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_length_bezout_reduced_card
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- Length of a finite incidence scheme is the intersection number. Let `F` be a cubic form in six
variables over `ℂ`, `a + b = 4`, and `M`, `N` complex matrices with `a + 1` and `b + 1` rows. If the
incidence zero scheme `Z ⊂ P^a × P^b` (cut out by four forms of bidegrees `(3,0)`, `(2,1)`, `(1,2)`,
`(0,3)`) is finite, then its length equals the top intersection number of the four divisor classes
of those bidegrees; if moreover `Z` is reduced, its number of points equals that length. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.incidence_length_bezout"]
theorem incidence_length_bezout (a b : ℕ) (hab : a + b = 4)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (hfin : Finite (incidenceZeroIdeal a b F hhom M N).subscheme) :
    incidenceZeroLength a b F hhom M N = bidegreeTopIntersection a b hab ∧
      (IsReduced (incidenceZeroIdeal a b F hhom M N).subscheme →
        incidenceZeroLength a b F hhom M N =
          (Nat.card (incidenceZeroIdeal a b F hhom M N).subscheme : ℤ)) := by
  exact ⟨
    incidence_length_bezout_length_eq_intersection a b hab F hhom M N hfin,
    fun hred => incidence_length_bezout_reduced_card a b hab F hhom M N hfin hred
  ⟩

end HodgeAtoms
