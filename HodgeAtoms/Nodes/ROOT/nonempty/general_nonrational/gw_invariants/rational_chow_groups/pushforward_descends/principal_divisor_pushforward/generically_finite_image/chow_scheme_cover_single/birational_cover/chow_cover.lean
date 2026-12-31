module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.proper_stack_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Chow cover (Stacks Tags 088U, 086A, 01J3): an algebraic space over a field whose stack is
Deligne-Mumford, separated and of finite type and is a whole integral closed substack of itself
has a proper birational morphism from an integral scheme that is separated, quasi-compact and
locally of finite type over the field. Normality is not claimed; that is the normalization step. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover"]
theorem chowSchemeCover_single_birationalCoverChowCover {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hW_top : W.W.objects.prop = ⊤) :
    ∃ (X : Scheme.{u})
      (hX_over : X.Over (Spec (.of K))),
      letI := hX_over
      IsIntegral X ∧
      IsSeparated (X ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (X ↘ Spec (.of K)) ∧
      QuasiCompact (X ↘ Spec (.of K)) ∧
      let XAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K)))
      let XStack := StackOver.ofAlgSpace XAlg
      ∃ (p_alg : XAlg ⟶ M)
        (pStack : StackOver.Hom XStack (StackOver.ofAlgSpace M)),
        pStack.left = HodgeAtoms.Stack.ofPresheafHom p_alg.left.hom ∧
        (∀ (hX_good : IsDeligneMumford XStack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack XStack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack XStack),
          IsProperMorphismDMStacks hX_good hM pStack) ∧
        (∃ (U : Scheme.{u}) (i : U ⟶ X) (j : yoneda.obj U ⟶ M.left.obj),
          Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧
          (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
          yoneda.map i ≫ p_alg.left.hom = j) := by
  obtain ⟨X, hX_over, hX_int, hX_sep, hX_lft, hX_qc, p_alg, hp_alg, hbirat⟩ :=
    chowCover_algebraicSpaceCover M hM W hW_top
  let XAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
    Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K)))
  obtain ⟨pStack, hStack_left, hStack_proper⟩ :=
    properAlgSpaceMap_inducesProperStackMorphism XAlg M hM p_alg hp_alg
  exact ⟨X, hX_over, hX_int, hX_sep, hX_lft, hX_qc, p_alg, pStack, hStack_left,
    hStack_proper, hbirat⟩

end HodgeAtoms.Stack
