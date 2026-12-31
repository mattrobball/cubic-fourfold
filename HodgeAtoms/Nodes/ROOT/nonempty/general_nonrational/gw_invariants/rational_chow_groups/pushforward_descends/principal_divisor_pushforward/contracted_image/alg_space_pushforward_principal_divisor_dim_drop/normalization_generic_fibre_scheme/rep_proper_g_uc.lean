module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.algebraic_space_iterated_pullback_points_projection
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A base change of a proper morphism of algebraic spaces over `Spec K` along a scheme-valued
point is universally closed: every further scheme base change induces a closed map of point
spaces. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.rep_proper_g_uc"]
theorem normalizationGenericFibre_repProper_g_uc {K : Type u} [Field K]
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
    IsUniversallyClosedHom (Limits.pullback.snd g.left.hom ψ) := by
  apply (isUniversallyClosedHom_iff _).mpr
  intro V s
  let f : StackInGroupoids.Hom (ofAlgSpace M₁.left) (ofAlgSpace M₂.left) :=
    ofPresheafHom g.left.hom
  let t : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace M₂.left) :=
    ofPresheafHom (yoneda.map s ≫ ψ)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack V)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack V)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (twoFibreProductStack f t)) :=
    dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack f t)
  obtain ⟨e, d, he⟩ :=
    algSpace_iterated_pullback_points_projection M₁.left M₂.left g.left.hom ψ s
  have h : IsClosedMap (stackPointsMap (X := twoFibreProductStack f t) (Y := schemeStack V)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) := by
    have h' := ((IsProperMorphismDMStacks.iff_stackPointsMap hM₁ hM₂ gStack).mp
      hg_proper).2.2.2 V t
    rw [hg_eq] at h'
    exact h'
  dsimp only at he
  rw [← he]
  exact d.symm.isClosedMap.comp (h.comp e.isClosedMap)

end HodgeAtoms.Stack
