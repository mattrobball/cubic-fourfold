module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HodgeAtoms

/-- The top classes in ℙ³ × ℙ¹ and ℙ² × ℙ² read off the coefficients 18 and 45. -/
@[blueprint "cubic_pointed_line_incidence_product"]
theorem cubicPointedLineIncidenceProduct {A : Type*} [CommRing A] (x y : A) :
    (3 * x) * (2 * x + y) * (x + 2 * y) * (3 * y) =
      18 * x ^ 3 * y + 45 * x ^ 2 * y ^ 2 + 18 * x * y ^ 3 := by
  ring

end HodgeAtoms
