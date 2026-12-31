module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- The normalization fibre coefficient of `f` on `ν` over `r₀`, cast from `ℤ` to `ℚ`,
equals the fibre-degree weighted sum of the principal divisor of `f` on `ν`. -/
@[blueprint "stack_div_nfc_eq_weighted"]
theorem stack_div_nfc_eq_weighted {K F : Type u} [Field K] [Field F]
    (X : StackOver (Spec (CommRingCat.of K))) (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) (f : (substackFunctionField X W)ˣ)
    (r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X) :
    (normalizationFiberCoefficient X k W hW ν f r₀ : ℚ) =
    (let p : ν.source.toOver ⟶ X.toOver := ν.nu ≫ ClosedSubstack.inclusionOver X W.W
     let z := principalDivisor K X k W hW ν f
     ∑ D ∈ z.support, (finitePointFiberDegree
       ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp p.left) r₀ : ℚ) * z D) := by
  have _ := hk
  unfold normalizationFiberCoefficient
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun D _ => ?_
  congr 1

end HodgeAtoms.Stack
