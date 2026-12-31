module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Coarse moduli spaces of Deligne–Mumford stacks

New-layer restatement (stacks over any base scheme `B`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old `coarseModuliSpaceDMStack` (stated there over `Spec ℂ`; nothing in
it uses the complex numbers: a geometric point over a `ℂ`-algebra `K` becomes any morphism
`Spec K ⟶` the stack).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A coarse moduli space of a stack `X` over `B` that is Deligne–Mumford, separated and of finite
type over `B`: an algebraic space `M` with a morphism `π : X ⟶ M` that is initial among morphisms
from `X` to algebraic spaces (each `g : X ⟶ A` is `π` followed by a unique `f : M ⟶ A`, up to an
invertible modification) and induces, for every algebraically closed field `K`, a bijection from
isomorphism classes of morphisms `Spec K ⟶ X` to `M(Spec K)`. -/
@[blueprint "def.stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack"]
def coarseModuliSpaceDMStack {B : Scheme.{u}} (X : StackOver B)
    (_hX : IsDeligneMumford X.X)
    (_hSeparated : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (_hFiniteType : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom X.X (ofAlgSpace M)) : Prop :=
  (∀ (A : AlgSpace.{u}) (g : StackInGroupoids.Hom X.X (ofAlgSpace A)),
      ∃! f : M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) g)) ∧
    IsGeometricPointBijection X.X M π

end HodgeAtoms.Stack
