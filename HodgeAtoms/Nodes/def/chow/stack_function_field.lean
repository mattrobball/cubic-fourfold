module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import Mathlib.AlgebraicGeometry.Properties

/-! # The function field of the closure of a point of a stack

For a stack in groupoids `X` over schemes and a point `ξ` of `|X|`, the ring `R(ξ)` of rational
functions on the reduced closure `V` of `ξ` (an integral closed substack when `X` is a
Deligne–Mumford stack): families assigning to every reduced scheme `T` and every object `x` of
`X(T)` all of whose points lie over `ξ` a global function on `T`, compatible with pullback along
morphisms of such pairs. Such a pair is a morphism from a reduced scheme to the residual gerbe of
`ξ`, so these families are the global functions of the residual gerbe at the generic point of `V`,
which form the function field of `V` (Vistoli 1989, section 3; Stacks Project, tags 06MU and
0DQQ-area). No closed substack is constructed: the families are read on `X` directly.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The ring `R(ξ)` of rational functions on the reduced closure of a point `ξ` of `|X|`: the
subring of the product, over all pairs `(T, x)` of a reduced scheme `T` and an object `x` of
`X(T)` such that every point of `T` maps to `ξ` in `|X|`, of the rings `Γ(T, 𝒪_T)`, consisting of
the families `s` with `s(T', x') = g^* s(T, x)` for every morphism of schemes `g : T' ⟶ T` with
`x'` isomorphic to `g^* x` in `X(T')`. -/
@[blueprint "def.chow.stack_function_field"]
noncomputable def functionField (X : StackInGroupoids.{u}) (ξ : StackPoints X) :
    Subring (∀ a : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}, Γ(a.1.1, ⊤)) where
  carrier := {s | ∀ a b : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}, ∀ g : b.1.1 ⟶ a.1.1,
    Nonempty (b.1.2 ≅ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
      s b = g.appTop (s a)}
  one_mem' := by
    intro a b g _
    simp
  mul_mem' := by
    intro s s' hs hs' a b g h
    simp [hs a b g h, hs' a b g h]
  zero_mem' := by
    intro a b g _
    simp
  add_mem' := by
    intro s s' hs hs' a b g h
    simp [hs a b g h, hs' a b g h]
  neg_mem' := by
    intro s hs a b g h
    simp [hs a b g h]

end HodgeAtoms.Stack
