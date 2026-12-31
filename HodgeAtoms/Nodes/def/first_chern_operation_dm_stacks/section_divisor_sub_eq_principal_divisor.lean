module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_sub_eq_divisorial_order

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The coefficient of the principal divisor of `f` at an integral closed substack `D` of
dimension `k` is the rational cast of the divisorial order `ord_D(f)`. -/
theorem coeff_principalDivisor (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (k : ℤ)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (f : (substackFunctionField X W)ˣ)
    (i : {D : IntegralClosedSubstack N.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    principalDivisor K X k W hW N f i =
      ((divisorialOrder K X W k hW N i.val (by simpa [i.2.2] using i.2.1)
        (Additive.ofMul f) : ℤ) : ℚ) := by
  simp only [principalDivisor, Finsupp.mapRange_apply]
  rw [← TauCeti.AlgebraicGeometry.WeilDivisor.coeff_eq_apply,
    TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor]

/-- For an invertible sheaf `M` on the normalization `a.source` of an integral closed substack `W`
of dimension `m ≥ 1` of a stack `Y` over a field `K`, the degree-`(m - 1)` section divisors of any
two nonzero rational sections `t₁, t₂` of `M` differ by the principal divisor of some unit `f` of
the function field of `W`. -/
@[blueprint "section_divisor_sub_eq_principal_divisor"]
theorem sectionDivisor_sub_eq_principalDivisor
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (m : ℤ) (hm : 1 ≤ m)
    (hW : W.dimension = if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (t₁ t₂ : rationalSection a.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection a.source.X M)
    (ht₂ : t₂ ≠ zeroRationalSection a.source.X M) :
    ∃ f : (substackFunctionField Y W)ˣ,
      sectionDivisor Y W a M t₁ ht₁ (m - 1) -
        sectionDivisor Y W a M t₂ ht₂ (m - 1) =
        principalDivisor K Y (m - 1) W hW a f := by
  obtain ⟨f, hf⟩ := sectionOrderSub_eq_divisorialOrder Y W m hm hW a M t₁ t₂ ht₁ ht₂
  refine ⟨f, ?_⟩
  ext i
  have hm1 : 0 ≤ m - 1 := by omega
  have hD : i.val.dimension =
      if 0 ≤ m - 1 then ((m - 1).toNat : WithBot ℕ∞) else ⊥ := by
    rw [if_pos hm1]
    exact i.2.1
  simp only [Finsupp.sub_apply, sectionDivisor_apply, coeff_principalDivisor]
  have h := hf i.val hD
  exact_mod_cast h

end HodgeAtoms.Stack
