module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The dual stack finite locally free module has the same constant rank as the
original module: its scheme pullback at every test point is the dual scheme
pullback, and dual finite locally free sheaves have the same rank. -/
theorem stackFiniteLocallyFree_dual_rank {Y' : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Y') (d : ℕ)
    (hM : ∀ (x : Pseudofunctor.CoGrothendieck Y'.toSchPseudofunctor) (t : x.base),
      (M.pullback x).rank t = d) :
    ∀ (x : Pseudofunctor.CoGrothendieck Y'.toSchPseudofunctor) (t : x.base),
      ((stackFiniteLocallyFree_dual M).pullback x).rank t = d := by
  intro x t
  have hdual : (stackFiniteLocallyFree_dual M).pullback x = (M.pullback x).dual := rfl
  rw [hdual]
  have hrank := congrArg (fun q : LocallyConstant x.base ℕ => q t)
    (FiniteLocallyFreeSheaf.rank_dual (M.pullback x))
  exact hrank.trans (hM x t)

/-- Given a conormal stack finite locally free module of constant rank `d` on a
Deligne-Mumford stack, its dual carries an algebraic vector bundle total-space
package of rank `d`. This is the `baseNormalModule` / `baseBundle` part of the
refined Gysin geometry for the dual of the conormal module, with
`baseNormalModule = stackFiniteLocallyFree_dual M`. -/
theorem exists_baseBundle_of_dual_rank {Y' : StackInGroupoids.{u}}
    (hY' : IsDeligneMumford Y') (M : StackFiniteLocallyFreeModule Y') (d : ℕ)
    (hM : ∀ (x : Pseudofunctor.CoGrothendieck Y'.toSchPseudofunctor) (t : x.base),
      (M.pullback x).rank t = d) :
    Nonempty (AlgebraicVectorBundleTotalSpaceZeroSection Y' hY' d
      (stackFiniteLocallyFree_dual M)) := by
  obtain ⟨bundle, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec Y' hY' d
    (stackFiniteLocallyFree_dual M) (stackFiniteLocallyFree_dual_rank M d hM)
  exact ⟨bundle⟩

end HodgeAtoms.Stack
