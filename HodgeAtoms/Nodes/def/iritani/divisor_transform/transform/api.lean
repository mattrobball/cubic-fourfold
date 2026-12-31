module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
import all HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform

public section
namespace HodgeAtoms

/-- Separate the polynomial and simple-pole terms of the expansion. -/
theorem divisorTransformPartialFractionExpansion_def {H : Type*} [Ring H]
    (e : LaurentPolynomial H) (p : Polynomial (LaurentPolynomial H))
    (a : ℕ+ →₀ LaurentPolynomial H) :
    divisorTransformPartialFractionExpansion e p a =
      (∑ m ∈ p.support, HahnSeries.single (-(m : ℤ)) (p.coeff m)) +
        ∑ k ∈ a.support,
          divisorTransformPoleExpansion e k * HahnSeries.single (0 : ℤ) (a k) := by
  rfl

end HodgeAtoms
