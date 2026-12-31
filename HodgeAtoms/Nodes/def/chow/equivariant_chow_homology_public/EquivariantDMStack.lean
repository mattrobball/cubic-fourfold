module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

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

/-- A separated finite-type Deligne–Mumford stack over `B` with a coherent action of
the specified split torus over `B`. -/
structure EquivariantDMStack (B : Scheme.{u}) (G : {G : Grp (Over B) // IsSplitTorusOver G}) where
  stack : FppfSliceStack B
  action : CoherentGroupPresheafAction (yonedaGrp.obj G.val) stack.val
  isDM : IsSeparatedDMFiniteType (StackOver.ofSlice stack.val stack.property.1 stack.property.2)








end HodgeAtoms.Stack
