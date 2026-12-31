module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_flat_pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Chern operations of a module of constant rank commute with flat pullback of pure relative
dimension `n`. -/
@[blueprint "chern_operations_flat_pullback"]
theorem chernOperationsDMStacks_flatPullback
    {K : Type u} [Field K] (Y Y' : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y) (hY' : IsSeparatedDMFiniteType Y')
    (g : StackOver.Hom Y' Y) (n : ℕ)
    (hg : IsFlatMorphismDMStacks g.left) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback g.left F).pullback x).rank t = r)
    (m : ℤ) (j : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y'.X)
        (by omega : m - (j : ℤ) + (n : ℤ) = m + (n : ℤ) - (j : ℤ)))
      (rationalChowFlatPullback hY' hY g hg n hgn (m - (j : ℤ))
        (chernOperationsDMStacks Y hY F r hF j m γ)) =
    chernOperationsDMStacks Y' hY' (stackFiniteLocallyFree_pullback g.left F) r hgF j
      (m + (n : ℤ)) (rationalChowFlatPullback hY' hY g hg n hgn m γ) :=
  chernOperationsDMStacks_naturality Y hY F r hF Y' hY' (stackFiniteLocallyFree_pullback g.left F)
    hgF (fun d => d + (n : ℤ)) (fun d => by omega)
    (fun d => rationalChowFlatPullback hY' hY g hg n hgn d)
    (fun d e x => segreOperations_flatPullback Y Y' hY hY' g n hg hgn F r hF hgF d e x) m j γ

end HodgeAtoms.Stack
