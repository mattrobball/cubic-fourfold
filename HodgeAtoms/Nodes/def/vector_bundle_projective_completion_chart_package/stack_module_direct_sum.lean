module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso.api
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import Mathlib.Data.Fintype.Order
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}








theorem finiteLocallyFree_pullbackBiprodIso_hom_inv_id {T' T : Scheme.{u}} (f : T' ⟶ T)
    (M N : FiniteLocallyFreeSheaf T) :
    biprod.lift ((FiniteLocallyFreeSheaf.pullback f).map biprod.fst)
        ((FiniteLocallyFreeSheaf.pullback f).map biprod.snd) ≫
      biprod.desc ((FiniteLocallyFreeSheaf.pullback f).map biprod.inl)
        ((FiniteLocallyFreeSheaf.pullback f).map biprod.inr) =
      𝟙 ((FiniteLocallyFreeSheaf.pullback f).obj (M ⊞ N)) := by
  simpa only [finiteLocallyFree_pullbackBiprodIso, Functor.mapBiprod_hom, Functor.mapBiprod_inv]
    using (finiteLocallyFree_pullbackBiprodIso f M N).hom_inv_id


@[blueprint "stackFiniteLocallyFree_biprod_trans_comp_fst"]
theorem stackFiniteLocallyFree_biprod_trans_comp_fst (M N : StackFiniteLocallyFreeModule Z)
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y) :
    (finiteLocallyFree_pullbackBiprodIso (f ≫ g).base (M.pullback y) (N.pullback y) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans M (f ≫ g))
          (stackFiniteLocallyFree_trans N (f ≫ g))).hom ≫ biprod.fst =
      (((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app
          (M.pullback y ⊞ N.pullback y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          (finiteLocallyFree_pullbackBiprodIso g.base (M.pullback y) (N.pullback y) ≪≫
            biprod.mapIso (stackFiniteLocallyFree_trans M g)
              (stackFiniteLocallyFree_trans N g))) ≪≫
      (finiteLocallyFree_pullbackBiprodIso f.base (M.pullback y') (N.pullback y') ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans M f)
          (stackFiniteLocallyFree_trans N f))).hom ≫ biprod.fst := by
  have projectionNaturality :=
    (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.hom.naturality_assoc
      (biprod.fst : M.pullback y ⊞ N.pullback y ⟶ M.pullback y)
      ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).hom ≫
        (stackFiniteLocallyFree_trans M f).hom)
  simp only [stackFiniteLocallyFree_trans_comp M f g, finiteLocallyFree_pullbackBiprodIso_hom,
    Iso.trans_hom, Functor.mapIso_hom, biprod.mapIso_hom, biprod.lift_fst_assoc, biprod.map_fst,
    ← Functor.map_comp_assoc, Category.assoc]
  simp only [Functor.comp_map] at projectionNaturality
  simp only [Functor.map_comp, Category.assoc]
  exact projectionNaturality

@[blueprint "stackFiniteLocallyFree_biprod_trans_comp_snd"]
theorem stackFiniteLocallyFree_biprod_trans_comp_snd (M N : StackFiniteLocallyFreeModule Z)
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y) :
    (finiteLocallyFree_pullbackBiprodIso (f ≫ g).base (M.pullback y) (N.pullback y) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans M (f ≫ g))
          (stackFiniteLocallyFree_trans N (f ≫ g))).hom ≫ biprod.snd =
      (((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app
          (M.pullback y ⊞ N.pullback y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          (finiteLocallyFree_pullbackBiprodIso g.base (M.pullback y) (N.pullback y) ≪≫
            biprod.mapIso (stackFiniteLocallyFree_trans M g)
              (stackFiniteLocallyFree_trans N g))) ≪≫
      (finiteLocallyFree_pullbackBiprodIso f.base (M.pullback y') (N.pullback y') ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans M f)
          (stackFiniteLocallyFree_trans N f))).hom ≫ biprod.snd := by
  have projectionNaturality :=
    (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.hom.naturality_assoc
      (biprod.snd : M.pullback y ⊞ N.pullback y ⟶ N.pullback y)
      ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans N g).hom ≫
        (stackFiniteLocallyFree_trans N f).hom)
  simp only [stackFiniteLocallyFree_trans_comp N f g, finiteLocallyFree_pullbackBiprodIso_hom,
    Iso.trans_hom, Functor.mapIso_hom, biprod.mapIso_hom, biprod.lift_snd_assoc, biprod.map_snd,
    ← Functor.map_comp_assoc, Category.assoc]
  simp only [Functor.comp_map] at projectionNaturality
  simp only [Functor.map_comp, Category.assoc]
  exact projectionNaturality









end HodgeAtoms.Stack
