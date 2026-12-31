module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

@[blueprint "stack_div_anchor_negative_coeff_zero"]
theorem stackDivAnchorNegativeCoeffZero {K F : Type u}
    [Field K] [Field F]
    (X : StackOver (Spec (CommRingCat.of K)))
    (k : ℤ) (hk : k < 0)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (f : (substackFunctionField X W)ˣ)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X) :
    normalizationFiberCoefficient X k W hW ν f r = 0 := by
  have hDivZero : principalDivisor K X k W hW ν f = 0 := by
    ext i
    exact absurd i.2.2 (by omega)
  unfold normalizationFiberCoefficient
  simp only [hDivZero, Finsupp.support_zero, Finset.sum_empty]

end HodgeAtoms.Stack
