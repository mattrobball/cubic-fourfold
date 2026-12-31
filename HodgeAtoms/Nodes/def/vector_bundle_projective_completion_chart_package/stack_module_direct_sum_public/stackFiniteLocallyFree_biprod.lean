module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso.api
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_trans_comp

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}













/-- The direct sum `M ⊕ N` of two Cartesian finite locally free modules on a stack `Z`. -/
def stackFiniteLocallyFree_biprod (M N : StackFiniteLocallyFreeModule Z) :
    StackFiniteLocallyFreeModule Z :=
  stackFiniteLocallyFree_ofTrans
    (fun y => M.pullback y ⊞ N.pullback y)
    (fun f =>
      finiteLocallyFree_pullbackBiprodIso f.base (M.pullback _) (N.pullback _) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans M f) (stackFiniteLocallyFree_trans N f))
    (stackFiniteLocallyFree_biprod_trans_id M N)
    (fun f g => stackFiniteLocallyFree_biprod_trans_comp M N f g)







end HodgeAtoms.Stack
