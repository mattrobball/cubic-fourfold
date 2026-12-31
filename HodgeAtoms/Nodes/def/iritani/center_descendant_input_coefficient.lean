module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion

public noncomputable section

namespace HodgeAtoms

/-- Read the coordinate of the nonnegative part of `z J|_Z - z` from the inverse-λ expansion
of the restricted J-function. The two Laurent exponents are read before taking the basis
coordinate, and the subtracted unit is in the zero Novikov and bulk coefficient. -/
@[blueprint "center_descendant_input_coefficient"]
def centerDescendantInputCoefficient
    {F D M J : Type} [TopologicalSpace F] [Zero D] [Zero M]
    (φ : Module.Basis J ℂ (OrdinaryCohomologyRing F ℂ))
    (expansion : D → M → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (i : J) (n : ℕ) (k : ℤ) (d : D) (m : M) : ℂ := by
  classical
  exact φ.repr (((expansion d m).coeff (-k)).coeff ((n : ℤ) - 1) -
    if d = 0 ∧ m = 0 ∧ n = 1 ∧ k = 0 then 1 else 0) i

/-- The coefficient formula for the descendant input in terms of the supplied inverse-λ
expansion. -/
theorem centerDescendantInputCoefficient_apply
    {F D M J : Type} [TopologicalSpace F] [Zero D] [Zero M]
    (φ : Module.Basis J ℂ (OrdinaryCohomologyRing F ℂ))
    (expansion : D → M → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (i : J) (n : ℕ) (k : ℤ) (d : D) (m : M) :
    centerDescendantInputCoefficient φ expansion i n k d m =
      φ.repr (((expansion d m).coeff (-k)).coeff ((n : ℤ) - 1) -
        (by classical exact if d = 0 ∧ m = 0 ∧ n = 1 ∧ k = 0 then 1 else 0)) i := by
  rfl

end HodgeAtoms
