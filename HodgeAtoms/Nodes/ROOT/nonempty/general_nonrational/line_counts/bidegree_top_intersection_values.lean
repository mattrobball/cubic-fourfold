module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_monomial_degrees_22
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_monomial_degrees_31
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection_expansion

@[expose] public section

namespace HodgeAtoms

/-- On `P³ × P¹` and on `P² × P²`, the top intersection number of the four divisors of bidegrees
`(3,0)`, `(2,1)`, `(1,2)`, `(0,3)` equals `18` and `45` respectively. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection_values"]
theorem bidegreeTopIntersection_values :
    bidegreeTopIntersection 3 1 rfl = 18 ∧ bidegreeTopIntersection 2 2 rfl = 45 := by
  have h1 := bidegreeTopIntersection_expansion.1
  have h2 := bidegreeTopIntersection_expansion.2
  have a1 := bidegreeMonomialDegrees31.1
  have a2 := bidegreeMonomialDegrees31.2.1
  have a3 := bidegreeMonomialDegrees31.2.2
  have b1 := bidegreeMonomialDegrees22.1
  have b2 := bidegreeMonomialDegrees22.2.1
  have b3 := bidegreeMonomialDegrees22.2.2
  refine ⟨?_, ?_⟩
  · rw [h1, a1, a2, a3]
    norm_num
  · rw [h2, b1, b2, b3]
    norm_num

end HodgeAtoms
