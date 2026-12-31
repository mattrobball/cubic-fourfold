module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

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


/-- On the class of a cycle, `c₁(L) ∩ -` is the cap product of the cycle. -/
@[simp]
theorem ChowGroup.chernCap_cycleClass {n : ℤ} (α : cyclesOfDimension X (n + 1)) :
    ChowGroup.chernCap k L (cycleClass α) = cyclesChernCap k L α :=
  by
    apply (StacksHomotopyBridge.tauCeti_chowEquiv (X ↘ Spec (.of k)) n).injective
    rw [tauCeti_chowEquiv_chernCap, StacksHomotopyBridge.tauCeti_chowEquiv_mk,
      Stacks.Chow.firstChernClassCapOnChow_mk, tauCeti_chowEquiv_cyclesChernCap]

end HodgeAtoms.Chow
