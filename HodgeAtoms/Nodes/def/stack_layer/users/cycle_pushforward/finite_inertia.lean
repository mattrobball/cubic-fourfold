module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space

/-!
# Finite inertia of a stack

New-layer restatement (pseudofunctors on all schemes of a universe `u`, no base) of the old
`coarse_dm_finite_inertia` (stated there over `Spec ℂ`; nothing in it uses the complex numbers):
for every object `a` over a scheme `T`, the algebraic space `Isom_T(a, a)` (the fibre of the inertia
over `a`) is finite over `T`, that is representable by finite morphisms of schemes.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- `X` has finite inertia: for every scheme `T`, every object `a` of `X` over `T` and every
representation `R` of `h_T ×_{a, X, a} h_T`, the morphism `Isom_T(a, a) → h_T` is representable by
finite morphisms of schemes (every base change along a scheme `T' → T` is a scheme finite over
`T'`). This is finiteness of the inertia `I_X → X` (Keel–Mori, Conrad Theorem 1.1), read on objects of
`X`: `Isom_T(a, a)` is the base change of `I_X` along `a`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.finite_inertia"]
def HasFiniteInertia (X : SchPseudofunctor.{u}) : Prop :=
  ∀ (T : Scheme.{u}) (a : (schemeStack T).toSchPseudofunctor.StrongTrans X)
    (R : SpaceRep a a),
    MorphismProperty.presheaf @IsFinite R.isomToBase

end HodgeAtoms.Stack
