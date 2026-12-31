module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}












theorem stackFiniteLocallyFree_biprod_trans_comp (M N : StackFiniteLocallyFreeModule Z)
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y) :
    finiteLocallyFree_pullbackBiprodIso (f ≫ g).base (M.pullback y) (N.pullback y) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans M (f ≫ g))
          (stackFiniteLocallyFree_trans N (f ≫ g)) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app
          (M.pullback y ⊞ N.pullback y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          (finiteLocallyFree_pullbackBiprodIso g.base (M.pullback y) (N.pullback y) ≪≫
            biprod.mapIso (stackFiniteLocallyFree_trans M g)
              (stackFiniteLocallyFree_trans N g))) ≪≫
      (finiteLocallyFree_pullbackBiprodIso f.base (M.pullback y') (N.pullback y') ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans M f)
          (stackFiniteLocallyFree_trans N f)) := by
  apply Iso.ext
  apply biprod.hom_ext
  · exact stackFiniteLocallyFree_biprod_trans_comp_fst M N f g
  · exact stackFiniteLocallyFree_biprod_trans_comp_snd M N f g








end HodgeAtoms.Stack
