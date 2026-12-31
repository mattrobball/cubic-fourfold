module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_stable_evaluation
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map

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






/-- The Edidin–Graham geometric comparison data for the quotient forgetful morphism at degree
`i`, with integer dimension parameter given by the supremum of the local dimensions at
geometric points. The parameter is zero when the dimension set is empty or unbounded above. -/
theorem EquivariantDMStack.comparisons
    (X : EquivariantDMStack S
      ⟨Tgrp, ⟨ULift (Fin r), inferInstance,
        ⟨(splitTorusOverSpecIso k (ULift (Fin r))).symm⟩⟩⟩) (i : ℤ) :
    let q := stackActionQuotientForget Tgrp X.stack X.action
    let d := X.toStackOver.chowDimension
    EdidinGrahamChowComparisons q i d :=
  Classical.choose (equivariantChow_stableEvaluation r X.stack X.action X.isDM i)



end HodgeAtoms.Stack
