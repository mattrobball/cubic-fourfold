module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}



















/-- If `E` has constant rank `r`, then `E ⊕ 𝒪_Z` has constant rank `r + 1`. -/
theorem stackFiniteLocallyFree_biprod_unit_rank (E : StackFiniteLocallyFreeModule Z) {r : ℕ}
    (hE : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackFiniteLocallyFree_biprod E (stackFiniteLocallyFree_unit Z)).pullback x).rank t =
      r + 1 := by
  change (E.pullback x ⊞
    (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)).rank t = r + 1
  rw [FiniteLocallyFreeSheaf.rank_biprod_apply, hE x t,
    InvertibleSheaf.rank_toFiniteLocallyFree_apply]

end HodgeAtoms.Stack
