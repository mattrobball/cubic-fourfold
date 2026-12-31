module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.IntersectionCommutativity.ChernCapDescent
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_descends

/-!
# The first Chern cap operator on Chow groups

For a field `k`, a scheme `X` locally of finite type over `k` and an invertible `𝒪_X`-module
`L`, the cap product `c₁(L) ∩ - : Z_{n+1}(X) → CH_n(X)` of Stacks 02SO
(`def.chow.first_chern_cap_cycles`) kills the cycles rationally equivalent to zero (Stacks 02TI,
`def.chow.first_chern_cap_descends`), so it induces an additive map
`c₁(L) ∩ - : CH_{n+1}(X) → CH_n(X)` on Tau Ceti's Chow groups
([Stacks, Lemma 42.28.2 (Tag 02TI)](https://stacks.math.columbia.edu/tag/02TI)).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (L : X.Modules) [SheafOfModules.isInvertible X L]

open StacksHomotopyBridge

/-- The Stacks rule for the chosen section divisors descends, by the correspondence of
principal divisor families and the vanishing on the TauCeti side. -/
@[blueprint "scheme_chern_rule_by_trivialization_descends"]
theorem sectionDivisorRule_descends (n : ℤ) :
    Stacks.Chow.FirstChernClassCapFactorsThroughRationalEquivalence
      (Stacks.Chow.fieldChowSituation k) (X ↘ Spec (.of k)) n (sectionDivisorRule k L n) := by
  intro β hβ
  obtain ⟨α, rfl⟩ := (AddEquiv.addSubgroupCongr
    (tauCeti_cycles_eq (X ↘ Spec (.of k)) (n + 1))).surjective β
  rw [← tauCeti_chowEquiv_cyclesChernCap]
  have hz : cyclesChernCap k L α = 0 :=
    (cyclesChernCap_ratEquiv_le_ker k L (n := n))
      ((tauCeti_ratEquiv_iff (X ↘ Spec (.of k)) (n + 1) α).mpr hβ)
  rw [hz, map_zero]

/-- **The first Chern cap operator** `c₁(L) ∩ - : CH_{n+1}(X) → CH_n(X)` (Stacks 02TI), the map
induced on Chow groups by the cap product on cycles `cyclesChernCap k L`. -/
@[blueprint "def.first_chern_cap_operator"]
noncomputable def ChowGroup.chernCap {n : ℤ} : ChowGroup X (n + 1) →+ ChowGroup X n :=
  let p := X ↘ Spec (.of k)
  (tauCeti_chowEquiv p n).symm.toAddMonoidHom.comp
    ((Stacks.Chow.firstChernClassCapOnChow (Stacks.Chow.fieldChowSituation k) p n
      (sectionDivisorRule k L n) (sectionDivisorRule_descends k L n)).comp
        (tauCeti_chowEquiv p (n + 1)).toAddMonoidHom)

/-- The comparison intertwines the descended operations on all Chow classes. -/
theorem tauCeti_chowEquiv_chernCap {n : ℤ} (α : ChowGroup X (n + 1)) :
    tauCeti_chowEquiv (X ↘ Spec (.of k)) n (ChowGroup.chernCap k L α) =
      Stacks.Chow.firstChernClassCapOnChow (Stacks.Chow.fieldChowSituation k)
        (X ↘ Spec (.of k)) n (sectionDivisorRule k L n) (sectionDivisorRule_descends k L n)
          (tauCeti_chowEquiv (X ↘ Spec (.of k)) (n + 1) α) := by
  exact (tauCeti_chowEquiv (X ↘ Spec (.of k)) n).apply_symm_apply _

end HodgeAtoms.Chow
