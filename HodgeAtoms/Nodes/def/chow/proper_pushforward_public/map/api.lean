module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import all HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map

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

/-- The proper pushforward of the class of a cycle is the class of its pushforward. -/
@[simp]
theorem map_cycleClass (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p] {n : ℤ}
    (α : cyclesOfDimension X n) : map k p (cycleClass α) = cycleClass (cyclesMap k p α) :=
  TauCeti.AlgebraicGeometry.Chow.ChowGroup.lift_cycleClass _ _ α





end HodgeAtoms.Chow.ChowGroup
