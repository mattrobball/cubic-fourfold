module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_id
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}









/-- The pullback biproduct comparison is the lift of the two pulled-back projections. -/
theorem finiteLocallyFree_pullbackBiprodIso_hom {T' T : Scheme.{u}} (f : T' ⟶ T)
    (M N : FiniteLocallyFreeSheaf T) :
    (finiteLocallyFree_pullbackBiprodIso f M N).hom =
      biprod.lift ((FiniteLocallyFreeSheaf.pullback f).map biprod.fst)
        ((FiniteLocallyFreeSheaf.pullback f).map biprod.snd) :=
  (FiniteLocallyFreeSheaf.pullback f).mapBiprod_hom M N

theorem stackFiniteLocallyFree_biprod_trans_id (M N : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    finiteLocallyFree_pullbackBiprodIso (𝟙 y.base) (M.pullback y) (N.pullback y) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans M (𝟙 y))
          (stackFiniteLocallyFree_trans N (𝟙 y)) =
      (FiniteLocallyFreeSheaf.pullbackId y.base).app (M.pullback y ⊞ N.pullback y) := by
  rw [stackFiniteLocallyFree_trans_id M y, stackFiniteLocallyFree_trans_id N y]
  apply Iso.ext
  apply biprod.hom_ext
  · simpa [finiteLocallyFree_pullbackBiprodIso, Functor.mapBiprod_hom,
      biprod.mapIso_hom] using (FiniteLocallyFreeSheaf.pullbackId y.base).hom.naturality biprod.fst
  · simpa [finiteLocallyFree_pullbackBiprodIso, Functor.mapBiprod_hom,
      biprod.mapIso_hom] using (FiniteLocallyFreeSheaf.pullbackId y.base).hom.naturality biprod.snd











end HodgeAtoms.Stack
