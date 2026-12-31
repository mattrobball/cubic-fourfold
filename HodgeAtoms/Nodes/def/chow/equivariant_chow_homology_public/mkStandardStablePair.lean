module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.RingTheory.Nagata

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
local notation "hB" q => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map q))








/-- Choose the standard approximation with `m = max c 1` and stability bound `c`.
Each torus coordinate scales its own block, and on the product of punctured affine
`m`-spaces the torsor projection projectivizes each block. -/
def mkStandardStablePair (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    EdidinGrahamStablePair (K := k) r v d :=
  let h := edidinGrahamStandardPair_geometry (K := k) r (max c 1) (by omega)
  let a := Classical.choose h
  letI := a.action
  let hex := Classical.choose_spec h
  let classifying := Classical.choose hex
  let hclassifies := (Classical.choose_spec hex).1
  let hpair : EdidinGrahamGoodPair T c := {
    dimension := a.dimension
    action := a.action
    linear := a.linear
    quotient := a.quotient
    separated := a.separated
    finiteType := a.finiteType
    quasiCompact := a.quasiCompact
    openTorsor := a.openTorsor
    isOpen := a.isOpen
    codimension := by
      have hle : (c : WithBot ℕ∞) ≤ ((max c 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast (le_max_left c 1)
      have hadd := add_le_add_left hle
        (topologicalKrullDim ((Set.range a.openTorsor.eps.left)ᶜ :
          Set (AffineSpace (ULift (Fin a.dimension)) S)))
      have hle' : topologicalKrullDim
          ((Set.range a.openTorsor.eps.left)ᶜ : Set (AffineSpace (ULift (Fin a.dimension)) S)) +
          (c : WithBot ℕ∞) ≤ topologicalKrullDim
          ((Set.range a.openTorsor.eps.left)ᶜ : Set (AffineSpace (ULift (Fin a.dimension)) S)) +
          ((max c 1 : ℕ) : WithBot ℕ∞) := by
        simpa [add_comm] using hadd
      exact le_trans hle' a.codimension }
  { codim := c
    stableRange := hc
    pair := hpair
    classifying := classifying
    classifies := hclassifies }

end HodgeAtoms.Stack
