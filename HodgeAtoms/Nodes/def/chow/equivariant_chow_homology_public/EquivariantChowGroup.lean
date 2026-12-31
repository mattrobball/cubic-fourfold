module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons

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







/-- The rational equivariant Chow group `A_i^T(X)` of a separated finite-type Deligne–Mumford
stack with a coherent split-torus action, defined via `edidinGrahamEquivariantChowGroup` when
`X` is nonempty and the zero submodule when `X` is empty. -/
@[blueprint "equivariant_chow_homology"]
def EquivariantChowGroup (X : AffineEquivariantDMStack k r) (i : ℤ) :
    Submodule ℚ (∀ a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
      rationalChowGroup (a.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X (i + a.pair.dimension - r)) := by
  classical
  exact if Nonempty (GeometricPoint X.toStackOver.X) then
    edidinGrahamEquivariantChowGroup (X.comparisons i)
  else
    ⊥


end HodgeAtoms.Stack
