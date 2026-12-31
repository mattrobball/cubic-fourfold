module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}




/-- The trivial rank-one finite locally free module `𝒪_Z` on a stack `Z`. -/
def stackFiniteLocallyFree_unit (Z : StackInGroupoids.{u}) :
    StackFiniteLocallyFreeModule Z :=
  stackFiniteLocallyFree_ofTrans
    (fun y => (InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base))
    (fun f => finiteLocallyFree_trivialPullbackIso f.base)
    (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
    (fun f g => finiteLocallyFree_trivialPullbackIso_comp f.base g.base)


/-- The realization of the unit Cartesian module has rank one at every test-scheme point. -/
theorem stackFiniteLocallyFree_unit_rank (Z : StackInGroupoids.{u})
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackFiniteLocallyFree_unit Z).pullback x).rank t = 1 := by
  exact InvertibleSheaf.rank_toFiniteLocallyFree_apply (InvertibleSheaf.trivial x.base) t

end HodgeAtoms.Stack
