module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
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
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "T" => Grp.X Tgrp





/-- The integer supremum of the local dimensions of a stack at its geometric points. -/
@[blueprint "HodgeAtoms.Stack.StackOver.chowDimension"]
noncomputable def StackOver.chowDimension {B : Scheme.{u}} (X : StackOver B) : ℤ :=
  sSup {m : ℤ | ∃ x : GeometricPoint X.X, HasDimensionAt X x m}




end HodgeAtoms.Stack
