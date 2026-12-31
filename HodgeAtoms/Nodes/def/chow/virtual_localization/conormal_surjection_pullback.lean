module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The map of action quotients induced by an equivariant map of torus-equivariant stacks. -/
abbrev equivariantQuotientMap (F X : AffineEquivariantDMStack k r)
    (i : F.action.action ⟶ X.action.action) :
    StackInGroupoids.Hom (stackActionQuotient Tgrp F.stack F.action).X
      (stackActionQuotient Tgrp X.stack X.action).X :=
  (stackActionQuotientMap Tgrp F.stack X.stack F.action X.action i).left







end HodgeAtoms.Stack
