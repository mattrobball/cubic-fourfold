module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_sub_eq_scheme_ord_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.divisorial_order_eq_scheme_ord_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For two nonzero rational sections `t₁, t₂` of an invertible sheaf `M` on the normalization
`a.source` of an integral closed substack `W` of dimension `m ≥ 1`, there is a unit `f` of the
function field of `W` whose divisorial order along every integral closed substack `D` of
`a.source` of dimension `m - 1` is the difference of the section orders of `t₁` and `t₂` along
`D`: the local order identity behind `section_divisor_sub_eq_principal_divisor`, on one divisor
at a time. -/
@[blueprint "section_order_sub_eq_divisorial_order"]
theorem sectionOrderSub_eq_divisorialOrder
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
      ∀ (D : IntegralClosedSubstack a.source)
        (hD : D.dimension = if 0 ≤ m - 1 then ((m - 1).toNat : WithBot ℕ∞) else ⊥),
        sectionOrder Y W a M t₁ ht₁ D - sectionOrder Y W a M t₂ ht₂ D =
          divisorialOrder K Y W (m - 1) hW a D hD (Additive.ofMul f) := by
  obtain ⟨f, hf⟩ := exists_unit_eq_chartRatio Y W a M t₁ t₂ ht₁ ht₂
  refine ⟨f, ?_⟩
  intro D hD
  obtain ⟨c, triv₁, triv₂, hM, hMiso, -, -, hdiff⟩ :=
    sectionOrderSub_eq_schemeOrd_chart Y W a M t₁ t₂ ht₁ ht₂ D
  letI : IsIntegral c.U := c.hIntegral
  letI : IsLocallyNoetherian c.U := c.hLocallyNoetherian
  obtain ⟨ρ, hρ, hdiv⟩ :=
    divisorialOrder_eq_schemeOrd_chart Y W m hm hW a D hD c.U c.p c.hp c.u c.hGeneric
  have hρf := hf D c triv₁ triv₂ hM hMiso ρ hρ
  rw [hdiff, ← hρf]
  exact (hdiv f).symm

end HodgeAtoms.Stack
