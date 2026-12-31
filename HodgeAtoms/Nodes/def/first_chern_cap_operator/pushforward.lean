module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_closed_pushforward
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

/-! Projection formula: the first Chern cap operator commutes with proper pushforward along a closed immersion. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.Chow

/-- Projection formula for a closed immersion `i : Z ⟶ X` over `k`: `c₁(M) ∩ i_* β = i_* (c₁(i^* M) ∩ β)` for every `β ∈ CH_{n+1}(Z)`. -/
@[blueprint "first_chern_cap_operator.pushforward"]
lemma ChowGroup.chernCap_pushforward (k : Type u) [Field k] {Z X : Scheme.{u}} [IsLocallyNoetherian Z] [IsLocallyNoetherian X]
    [Z.Over (Spec (CommRingCat.of k))] [X.Over (Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) [SheafOfModules.isInvertible X M] {n : ℤ}
    (β : ChowGroup Z (n + 1)) :
    HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n) (ChowGroup.pushforward i β) =
      ChowGroup.pushforward i
        (HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback i).obj M) (n := n) β) := by
  classical
  obtain ⟨β', rfl⟩ := cycleClass_surjective β
  rw [ChowGroup.pushforward_cycleClass, HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass,
    HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
  change cycleClass (HodgeAtoms.Chow.cyclesChernCapCycle k M (cyclesPushforward i β')) =
    ChowGroup.pushforward i
      (cycleClass (HodgeAtoms.Chow.cyclesChernCapCycle k ((Scheme.Modules.pullback i).obj M) β'))
  rw [ChowGroup.pushforward_cycleClass, cycleClass_eq_cycleClass_iff]
  obtain ⟨c, hc, hrep⟩ := HodgeAtoms.Chow.exists_chernCapCycle_cyclesPushforward_eq k M i β'
  have hDiff : HodgeAtoms.Chow.cyclesChernCapCycle k M (cyclesPushforward i β') -
      cyclesPushforward i (HodgeAtoms.Chow.cyclesChernCapCycle k ((Scheme.Modules.pullback i).obj M) β') =
      cyclesPushforward i c := by
    apply Subtype.ext
    rw [AddSubgroup.coe_sub]
    change HodgeAtoms.Chow.chernCapCycle M (cyclesPushforward i β' : AlgebraicCycle X ℤ) - _ = _
    rw [hrep, map_add, AddSubgroup.coe_add]
    abel
  rw [hDiff]
  exact cyclesPushforward_mem_ratEquiv i hc

end HodgeAtoms.Chow
