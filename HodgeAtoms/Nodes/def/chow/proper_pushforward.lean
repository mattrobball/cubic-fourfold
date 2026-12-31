module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api

/-!
# Proper pushforward on Chow groups

Let `k` be a field and `p : X ⟶ Y` a proper morphism over `k` of schemes locally of finite type
over `k`. Since the pushforward of cycles `Chow.cyclesMap k p` sends cycles rationally equivalent
to zero to cycles rationally equivalent to zero (Stacks 02S2, `def.chow.pushforward_ratequiv`), it
descends to the proper pushforward `p_* : CH_n(X) →+ CH_n(Y)` of Chow groups
([Stacks, Section 42.20](https://stacks.math.columbia.edu/tag/02S2); Fulton, *Intersection
Theory*, Theorem 1.4). It is functorial (`map_id`, `map_comp`, from Tau Ceti's `cyclesMap_id` and
`cyclesMap_comp`, Stacks 02R5) and agrees with Tau Ceti's closed-immersion pushforward
`ChowGroup.pushforward` along closed immersions over `k` (`map_eq_pushforward`).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardChow.lean (`Stacks.Chow.properChowPushforward`,
`Stacks.Chow.eq_properChowPushforward`) and
StacksFrontier/AlgebraicGeometry/Chow/ChernClassHigher/Transport.lean
(`Stacks.Chow.properChowPushforward_id`), Apache-2.0. Modified: restated on Tau Ceti's Chow
carrier over a field, as a lift of `Chow.cyclesMap`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow.ChowGroup

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (Z ↘ Spec (.of k))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]


variable {k}


variable (k)

/-- The proper pushforward along the identity is the identity. -/
@[simp]
theorem map_id {n : ℤ} : map k (𝟙 X) (n := n) = AddMonoidHom.id (ChowGroup X n) := by
  ext α
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, map_cycleClass, cyclesMap_id,
    AddMonoidHom.id_apply]

/-- The proper pushforward on Chow groups is functorial: `(q ∘ p)_* = q_* ∘ p_*`. -/
theorem map_comp (p : X ⟶ Y) (q : Y ⟶ Z) [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))]
    [IsProper p] [IsProper q] {n : ℤ} :
    map k (p ≫ q) (n := n) = (map k q).comp (map k p) := by
  ext α
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, map_cycleClass, cyclesMap_comp]

/-- Along a closed immersion over `k`, the proper pushforward on Chow groups is Tau Ceti's
closed-immersion pushforward `ChowGroup.pushforward`. -/
theorem map_eq_pushforward (i : X ⟶ Y) [i.IsOver (Spec (.of k))] [IsClosedImmersion i] {n : ℤ} :
    map k i (n := n) = TauCeti.AlgebraicGeometry.Chow.ChowGroup.pushforward i := by
  ext α
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, map_cycleClass,
    TauCeti.AlgebraicGeometry.Chow.ChowGroup.pushforward_cycleClass,
    cyclesMap_eq_cyclesPushforward]

end HodgeAtoms.Chow.ChowGroup
