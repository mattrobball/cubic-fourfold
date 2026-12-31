module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The order of a rational function along a divisor of a normalization

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`divisorialOrder` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers; the field base is the one `intrinsicValuation_existsUnique` needs). Repointed to the
replacement `CategoryTheory.Over.Hom.left`: the normalization morphisms in the providers this
definition reads (`normalizationDatum`, `intrinsicValuation_existsUnique`) are morphisms of the
over category on `h_S`, so their underlying morphism is `CategoryTheory.Over.Hom.left`, not the
retired project abbreviation `StackOver.Hom.hom`; this definition itself names no retired
declaration.
-/

@[expose] public noncomputable section

open AlgebraicGeometry
open scoped WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a field `K`, a stack `X` over `K`, an integer `k`, an integral closed substack `W` of `X`
of dimension `k + 1`, a normalization datum `N` of `W` with source `S`, and an integral closed
substack `D` of `S` of dimension `k`, the order `ord_D : Additive (κ(W)ˣ) →+ ℤ`: the unique
monoid-with-zero homomorphism `v_D : κ(W) →*₀ ℤᵐ⁰` of `intrinsicValuation_existsUnique`, restricted
to units with `Units.map`, read in `ℤ` through `WithZero.unitsWithZeroEquiv`, and made additive
with `MonoidHom.toAdditiveLeft`. -/
@[blueprint "def.stack_layer.users.dm_stacks.divisorial_order"]
def divisorialOrder (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (D : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥) :
    Additive (substackFunctionField X W)ˣ →+ ℤ :=
  MonoidHom.toAdditiveLeft
    ((WithZero.unitsWithZeroEquiv.toMonoidHom).comp
      (Units.map
        ((intrinsicValuation_existsUnique K X W k hW N D hD).choose.toMonoidHom)))

end HodgeAtoms.Stack.IntegralSubstack
