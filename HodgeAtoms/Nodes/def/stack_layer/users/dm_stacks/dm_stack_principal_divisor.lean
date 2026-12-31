module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_cycle_group_dm_stack
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic

/-!
# The principal divisor of a rational function on the normalization of an integral substack

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`principalDivisor` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers; the field base is the one the orders along divisors need).
-/

@[expose] public noncomputable section

open AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a field `K`, a stack `X` over `K`, an integer `k`, an integral closed substack `W`
of `X` of dimension `k + 1` (its fields make `X` separated, Deligne–Mumford and of finite type over
`K`), a normalization datum `N` of `W` with source `S`, and a unit `f` of the function field
`κ(W)`, the principal divisor of `f` on `S`: the rational `k`-cycle on `S` whose coefficient at
each integral closed substack `D` of `S` of dimension `k` is the integer `ord_D(f)` (`divisorialOrder`), cast to `ℚ`. It is TauCeti's
`OrderSystem.principalDivisor` for the orders `ord_D` and their finite-support theorem. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_principal_divisor"]
def principalDivisor (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (k : ℤ)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (f : (substackFunctionField X W)ˣ) :
    rationalCycleGroupDMStack N.source
      N.sourceWhole.isDeligneMumford N.sourceWhole.isSeparated
      N.sourceWhole.isFiniteType k := by
  classical
  let Index := {D : IntegralClosedSubstack N.source //
    D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}
  let orderSystem : TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem Index
      (Additive (substackFunctionField X W)ˣ) := {
    ord := fun i => divisorialOrder K X W k hW N i.1 (by
      simpa [i.2.2] using i.2.1)
    finite_support := fun g => by
      have hfinite := divisorialOrder_finite_support K X W k hW N g
      apply (hfinite.preimage (f := fun i : Index => i.1)
        (fun _ _ _ _ h => Subtype.ext h)).subset
      intro i hi
      have hD : i.1.dimension =
          if 0 ≤ k then ((Int.toNat k : ℕ∞) : WithBot ℕ∞) else ⊥ := by
        simpa [i.2.2] using i.2.1
      exact ⟨hD, hi⟩
  }
  exact Finsupp.mapRange (fun z : ℤ => (z : ℚ)) (by norm_num)
    (orderSystem.principalDivisor (Additive.ofMul f))

end HodgeAtoms.Stack.IntegralSubstack
