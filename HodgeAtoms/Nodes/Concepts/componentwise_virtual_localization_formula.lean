module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.localized_virtual_cycle_and_insertions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.GroupTheory.Complement
public import Mathlib.RingTheory.PicardGroup

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "F(" k "," r "," I ")" =>
  (⟨(I).stack, trivialCoherentAction (yonedaGrp.obj T(k,r)) (I).stack.val, (I).isDM⟩ :
    AffineEquivariantDMStack k r)

/-- A fixed-component formula in localized equivariant Chow with integration
of a specified set of operational insertions. Every summand is characterized
by its geometric contribution predicate. The ambient class and the
contribution predicates are parameters of this schema: the geometric
identifications (the ambient class is the localized equivariant virtual
fundamental class and each contribution is a fixed virtual class divided
by the inverse virtual Euler class) must be supplied by the caller, as
the stable-map specialization does. -/
@[blueprint "componentwise_virtual_localization_formula"]
def ComponentwiseVirtualLocalizationFormula {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {L : StackOver (Spec (CommRingCat.of k))}
    (ev : StackOver.Hom L X.toStackOver)
    (term : ∀ (c : ConnectedComponents (StackPoints L.X)), FixedComponentLocalizationInclusion X ev c →
      (F : AffineEquivariantDMStack k r) → LocalizedEquivariantChow F → Prop)
    (insertions : Set (equivariantOperationalChowRing X)) (virtualClass : LocalizedEquivariantChow X) : Prop :=
  let C := ConnectedComponents (StackPoints L.X)
  let T := T(k,r)
  let pt := equivariantChowPoint (k := k) r
  let p := equivariantChowToPoint X
  ∃ finite : Fintype C,
    letI := finite
    ∃ (I : ∀ c : C, FixedComponentLocalizationInclusion X ev c) (F : C → AffineEquivariantDMStack k r)
      (i : ∀ c, (F c).action.action ⟶ X.action.action),
      (∀ c, F c = F(k,r,I c)) ∧ (∀ c, HEq (i c) (I c).equivariant) ∧
      let q (c : C) := equivariantChowToPoint (F c)
      ∃ (hi : ∀ c, IsProperMorphismDMStacks (F c).isDM X.isDM
          (coherentActionUnderlyingMap T (F c).stack (F c).action X.stack X.action (i c)))
        (hp : IsProperMorphismDMStacks X.isDM pt.isDM
          (coherentActionUnderlyingMap T X.stack X.action pt.stack pt.action p))
        (hq : ∀ c, IsProperMorphismDMStacks (F c).isDM pt.isDM
          (coherentActionUnderlyingMap T (F c).stack (F c).action pt.stack pt.action (q c))),
        (∀ c : C, ∃! x : LocalizedEquivariantChow (F c), term c (I c) (F c) x) ∧
        ∀ (x : ∀ c, LocalizedEquivariantChow (F c)), (∀ c, term c (I c) (F c) (x c)) →
          LocalizedVirtualCycleAndInsertions X pt F i p q hi hp hq insertions virtualClass x
            (fun y => y = virtualClass) (fun c y => term c (I c) (F c) y)

end HodgeAtoms
