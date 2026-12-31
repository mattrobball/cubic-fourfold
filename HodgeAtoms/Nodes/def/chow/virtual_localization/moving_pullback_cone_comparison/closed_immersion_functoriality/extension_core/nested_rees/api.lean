module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees

public section
namespace HodgeAtoms
open LaurentPolynomial

/-- Generators of the second centre in the first extended Rees ring. -/
theorem nestedIdeal_eq_span {R : Type*} [CommRing R] (I J : Ideal R) :
    nestedIdeal I J = Ideal.span ({x : I.extendedReesAlgebra | ∃ b ∈ J, x = algebraMap R _ b} ∪
      {x : I.extendedReesAlgebra | ∃ a ∈ I, (x : LaurentPolynomial R) = C a * T 1}) := by
  rfl

end HodgeAtoms
