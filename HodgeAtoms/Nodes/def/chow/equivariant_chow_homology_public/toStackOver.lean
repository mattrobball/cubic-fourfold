module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantDMStack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "T" => Grp.X Tgrp


/-- Forget the split-torus action and apply `StackOver.ofSlice` to obtain
the underlying stack over the base scheme `B`. -/
abbrev EquivariantDMStack.toStackOver {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}} (X : EquivariantDMStack B G) : StackOver B :=
  StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2







end HodgeAtoms.Stack
