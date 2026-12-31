module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.localized_equivariant_chow_cap
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms

universe u w
variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The formal pair of sum identities for a specified ambient class and
specified contributions under proper maps, together with the geometric
identification predicates supplied by the caller. This predicate alone does
not assert that the ambient class is a virtual fundamental class or that
the contributions are fixed classes divided by inverse virtual Euler
classes; those identifications are exactly `ambientIsVirtual` and
`contributionIsFixed`, imposed separately by the consuming statement. -/
@[blueprint "localized_virtual_cycle_and_insertions"]
def LocalizedVirtualCycleAndInsertions {Idx : Type w} [Fintype Idx]
    (X Z : AffineEquivariantDMStack k r) (F : Idx → AffineEquivariantDMStack k r)
    (i : ∀ c, (F c).action.action ⟶ X.action.action) (p : X.action.action ⟶ Z.action.action)
    (q : ∀ c, (F c).action.action ⟶ Z.action.action)
    (hi : ∀ c, IsProperMorphismDMStacks (F c).isDM X.isDM
      (coherentActionUnderlyingMap Tgrp (F c).stack (F c).action X.stack X.action (i c)))
    (hp : IsProperMorphismDMStacks X.isDM Z.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action Z.stack Z.action p))
    (hq : ∀ c, IsProperMorphismDMStacks (F c).isDM Z.isDM
      (coherentActionUnderlyingMap Tgrp (F c).stack (F c).action Z.stack Z.action (q c)))
    (insertions : Set (equivariantOperationalChowRing X)) (v : LocalizedEquivariantChow X)
    (x : ∀ c, LocalizedEquivariantChow (F c))
    (ambientIsVirtual : LocalizedEquivariantChow X → Prop)
    (contributionIsFixed : ∀ c, LocalizedEquivariantChow (F c) → Prop) : Prop :=
  ambientIsVirtual v ∧ (∀ c, contributionIsFixed c (x c)) ∧
  v = ∑ c, localizedEquivariantChowPushforward (F c) X (i c) (hi c) (x c) ∧
  ∀ α ∈ insertions, localizedEquivariantChowPushforward X Z p hp (localizedEquivariantChowCap X α v) =
    ∑ c, localizedEquivariantChowPushforward (F c) Z (q c) (hq c)
      (localizedEquivariantChowCap (F c) (equivariantOpPullback (i c) α) (x c))

end HodgeAtoms
