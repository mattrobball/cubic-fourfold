module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) Point
local notation "hB" q => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map q))

/-- A good pair for the split torus, with its classifying map and stable-range inequality. -/
structure EdidinGrahamStablePair (t : ℕ) (v d : ℤ) where
  codim : ℕ
  stableRange : d - v < codim
  pair : EdidinGrahamGoodPair (T t) codim
  classifying : StackOver.Hom (hB pair.quotient.hom) (BT t)
  classifies : Nonempty
    ((classifying.left.app ⟨op pair.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 pair.quotient.left⟩⟩ ≅
      (show (BT t).X.toSchPseudofunctor.obj ⟨op pair.quotient.left⟩ from
        SliceExtension.mk pair.quotient.hom pair.torsorObject))










end HodgeAtoms.Stack
