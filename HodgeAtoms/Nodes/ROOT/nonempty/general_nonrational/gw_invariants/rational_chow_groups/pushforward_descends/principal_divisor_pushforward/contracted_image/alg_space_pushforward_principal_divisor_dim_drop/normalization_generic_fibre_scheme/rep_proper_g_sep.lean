module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom

import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import Mathlib.CategoryTheory.MorphismProperty.Limits

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A base change of a proper morphism of algebraic spaces over `Spec K` along a scheme-valued
point is separated: its diagonal is a representable closed immersion. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.rep_proper_g_sep"]
theorem normalizationGenericFibre_repProper_g_sep {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (T : Scheme.{u}) (ψ : yoneda.obj T ⟶ M₂.left.obj) :
    IsSeparatedHom (Limits.pullback.snd g.left.hom ψ) := by
  let C := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}
  have : MorphismProperty.RespectsIso C :=
    MorphismProperty.relative_respectsIso (P := @AlgebraicGeometry.IsClosedImmersion.{u})
      (F := yoneda)
  have : MorphismProperty.IsStableUnderBaseChange C :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      (P := @AlgebraicGeometry.IsClosedImmersion.{u})
  have hw : g.left.hom ≫ M₂.hom.hom = M₁.hom.hom :=
    congrArg (fun f : M₁.left ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) => f.hom)
      (Over.w g)
  have hsep : C.diagonal M₁.hom.hom := by
    rw [MorphismProperty.diagonal_iff]
    exact (isSeparatedHom_iff M₁.hom.hom).mp ((algebraic_space_agreement_separated M₁).mp hM₁.2.1)
  rw [← hw] at hsep
  rw [MorphismProperty.diagonal_iff, pullback.diagonal_comp] at hsep
  have hg : C.diagonal g.left.hom := by
    rw [MorphismProperty.diagonal_iff]
    refine C.of_postcomp (W' := MorphismProperty.monomorphisms _) _ _ ?_ hsep
    change Mono _
    infer_instance
  exact (isSeparatedHom_iff _).mpr (C.diagonal.pullback_snd _ ψ hg)

end HodgeAtoms.Stack
