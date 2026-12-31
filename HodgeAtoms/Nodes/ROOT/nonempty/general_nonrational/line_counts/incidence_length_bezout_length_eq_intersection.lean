module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_length_eq_euler_characteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_euler_characteristic_eq_bidegree_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- Step 1 of the incidence-length Bézout argument: when the incidence zero scheme is finite,
    its length (degree of its zero-cycle) equals the top intersection number of the four
    bidegree divisors. This is the Koszul/euler-characteristic equality, split out so the
    reduced-cardinality step can be proved separately. -/
@[blueprint "incidence_length_bezout_length_eq_intersection"]
theorem incidence_length_bezout_length_eq_intersection (a b : ℕ) (hab : a + b = 4)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (hfin : Finite (incidenceZeroIdeal a b F hhom M N).subscheme) :
    incidenceZeroLength a b F hhom M N = bidegreeTopIntersection a b hab := by
  let I := incidenceZeroIdeal a b F hhom M N
  let Z := I.subscheme
  letI : Z.Over (Spec (.of ℂ)) := ⟨I.subschemeι ≫
    pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
      (standardProjectiveO1 a).1.hom⟩
  exact (incidence_length_eq_euler_characteristic a b F hhom M N hfin).trans
    (incidence_euler_characteristic_eq_bidegree_intersection a b hab F hhom M N hfin)

end HodgeAtoms
