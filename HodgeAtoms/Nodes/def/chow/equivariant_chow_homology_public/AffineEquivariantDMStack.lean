module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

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



/-- Equivariant stacks over an affine base for the standard affine model of the rank-`r`
split torus. -/
abbrev AffineEquivariantDMStack (R : Type u) [CommRing R] (r : ℕ) :=
  EquivariantDMStack (Spec (CommRingCat.of R))
    ⟨TauCeti.SplitTorus.groupScheme R (ULift (Fin r)),
      ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso R (ULift (Fin r))).symm⟩⟩⟩






end HodgeAtoms.Stack
