module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_transport
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Tgrp" t => TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
local notation "T" t => Grp.X (Tgrp t)

/-- The ordinary Gysin and proper pushforward hypotheses on a square transported
across a fibre product over the test stack. -/
structure RefinedGysinTransportFacts {S₀ : Scheme.{u}} {X' X V U : StackOver S₀}
    (j : StackOver.Hom X' X) (g : StackOver.Hom V X) (p : StackOver.Hom U V) (d : ℕ) : Prop where
  immersionSourceDM : IsSeparatedDMFiniteType X'
  immersionTargetDM : IsSeparatedDMFiniteType X
  testDM : IsSeparatedDMFiniteType V
  regular : IsStackRegularClosedImmersionOfCodimension d j.left
  projectionEquiv : ∀ b, ((StackOver.twoFibreProductFst
    (StackOver.twoFibreProductFst g j) p).left.app b).toFunctor.IsEquivalence
  productDM : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g j)
  transportedDM : IsSeparatedDMFiniteType U
  proper : IsProperMorphismDMStacks productDM transportedDM
    (StackOver.twoFibreProductTransport (StackOver.twoFibreProductFst g j) p projectionEquiv)


end HodgeAtoms.Stack
