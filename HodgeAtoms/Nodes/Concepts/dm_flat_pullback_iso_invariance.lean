module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import Mathlib.Analysis.Normed.Order.Lattice
import HodgeAtoms.Nodes.Concepts.flat_pullback_cycle_map_congr_two_iso

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two 2-isomorphic flat morphisms of separated finite-type Deligne–Mumford stacks
over a field induce the same rational Chow flat pullback in each degree. The
2-isomorphism identifies the scheme-theoretic inverse images X×_Y V over X, so
their components and generic lengths agree. -/
@[blueprint "dm_flat_pullback_iso_invariance"]
theorem dmFlatPullbackIsoInvariance {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f g : StackOver.Hom X Y)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor)) f.left g.left)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (r : ℕ) (df : IsPureRelativeDimensionDMStacks f.left r)
    (dg : IsPureRelativeDimensionDMStacks g.left r) (n : ℤ) :
    rationalChowFlatPullback hX hY f hf r df n = rationalChowFlatPullback hX hY g hg r dg n := by
  have hCycle :
      FlatPullback k hX hY f hf r df n = FlatPullback k hX hY g hg r dg n :=
    flatPullbackCycleMap_congr_twoIso hX hY f g cell hf hg r df dg n
  have hRat :
      rationalChowFlatPullback hX hY f hf r df n =
        rationalChowFlatPullback hX hY g hg r dg n := by
    simp only [rationalChowFlatPullback, hCycle]
  exact hRat

end HodgeAtoms.Stack
