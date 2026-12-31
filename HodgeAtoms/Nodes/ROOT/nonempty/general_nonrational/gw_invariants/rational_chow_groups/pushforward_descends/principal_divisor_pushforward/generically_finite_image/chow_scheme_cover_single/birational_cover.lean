module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.normalization_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_dense_open_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_points_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Chow's lemma (Stacks Tag 088U) followed by normalization (Tag 0BXR): an algebraic space over
a field whose stack is Deligne-Mumford, separated and of finite type and is a whole integral
closed substack of itself has a proper birational morphism from a normal integral scheme that is
separated, quasi-compact and locally of finite type over the field. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single.birational_cover"]
theorem chowSchemeCover_single_birationalCover {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hW_top : W.W.objects.prop = ⊤) :
    ∃ (S : Scheme.{u})
      (hS_over : S.Over (Spec (.of K))),
      letI := hS_over
      IsIntegral S ∧
      IsNormalScheme S ∧
      IsSeparated (S ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (S ↘ Spec (.of K)) ∧
      QuasiCompact (S ↘ Spec (.of K)) ∧
      let SAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))
      let SStack := StackOver.ofAlgSpace SAlg
      ∃ (h_alg : SAlg ⟶ M)
        (hStack : StackOver.Hom SStack (StackOver.ofAlgSpace M)),
        hStack.left = HodgeAtoms.Stack.ofPresheafHom h_alg.left.hom ∧
        (∀ (hS_good : IsDeligneMumford SStack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack SStack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack SStack),
          IsProperMorphismDMStacks hS_good hM hStack) ∧
        (∃ (U : Scheme.{u}) (i : U ⟶ S) (j : yoneda.obj U ⟶ M.left.obj),
          Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧
          (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
          yoneda.map i ≫ h_alg.left.hom = j) := by
  have mapComp {A B C : SchemePresheaf.{u}} (f : A ⟶ B) (g : B ⟶ C) :
      HodgeAtoms.Stack.ofPresheafHom (f ≫ g) =
        HodgeAtoms.Stack.ofPresheafHom f ≫
          HodgeAtoms.Stack.ofPresheafHom g := by
    apply strongTrans_eq_of_pt
    intro U x
    rfl
  obtain ⟨X, hX_over, hX_int, hX_sep, hX_lft, hX_qc, p_alg, pStack, hp_eq, hp_proper,
    hX_birat⟩ :=
    chowSchemeCover_single_birationalCoverChowCover M hM W hW_top
  let _ := hX_over
  let XAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
    Over.mk (AlgSpace.ofScheme.map (X ↘ Spec (.of K)))
  let XStack := StackOver.ofAlgSpace XAlg
  haveI : IsIntegral X := hX_int
  have hX_good : IsDeligneMumford XStack.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack XStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack XStack := by
    let X_over : Over (Spec (.of K)) := Over.mk (X ↘ Spec (.of K))
    have hgood := @schemeStackOver_dm_ft (Spec (.of K)) X_over
      (by change IsSeparated (X ↘ Spec (.of K)); exact hX_sep)
      (by change LocallyOfFiniteType (X ↘ Spec (.of K)); exact hX_lft)
      (by change QuasiCompact (X ↘ Spec (.of K)); exact hX_qc)
    simpa [XStack, XAlg, X_over, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
      AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood
  obtain ⟨S, hS_over, hS_int, hS_norm, hS_sep, hS_lft, hS_qc, nu_alg, nuStack, hnu_eq,
    hnu_proper, hS_birat⟩ :=
    chowSchemeCover_single_birationalCoverNormalizationCover X hX_over hX_sep hX_lft hX_qc
  let _ := hS_over
  let SAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
    Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))
  let SStack := StackOver.ofAlgSpace SAlg
  let h_alg : SAlg ⟶ M := nu_alg ≫ p_alg
  let hStack : StackOver.Hom SStack (StackOver.ofAlgSpace M) :=
    show SStack.toOver ⟶ (StackOver.ofAlgSpace M).toOver from nuStack ≫ pStack
  have hh_eq : hStack.left = HodgeAtoms.Stack.ofPresheafHom h_alg.left.hom := by
    change nuStack.left ≫ pStack.left =
      HodgeAtoms.Stack.ofPresheafHom (nu_alg.left.hom ≫ p_alg.left.hom)
    rw [hnu_eq, hp_eq]
    exact (mapComp nu_alg.left.hom p_alg.left.hom).symm
  have hh_proper : ∀ (hS_good : IsDeligneMumford SStack.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack SStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack SStack),
      IsProperMorphismDMStacks hS_good hM hStack := by
    intro hS_good
    exact dmStackProperComposition hS_good hX_good hM nuStack pStack
      (hnu_proper hS_good hX_good) (hp_proper hX_good)
  obtain ⟨U_S, i_S, j_S, hU_S, hi_S, hi_S_dense, hj_S, hj_S_dense, hS_comm⟩ := hS_birat
  obtain ⟨U_X, i_X, j_X, hU_X, hi_X, hi_X_dense, hj_X, hj_X_dense, hX_comm⟩ := hX_birat
  have hS_open : ∃ (U : Scheme.{u}) (i : yoneda.obj U ⟶ SAlg.left.obj)
      (j : yoneda.obj U ⟶ XAlg.left.obj),
      Nonempty U ∧ (@IsOpenImmersion).presheaf i ∧ DenseRange (Points.map i) ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
      i ≫ nu_alg.left.hom = j :=
    ⟨U_S, yoneda.map i_S, j_S, hU_S, MorphismProperty.relative_map hi_S,
      (schemePointsDenseRange_iff i_S).2 hi_S_dense, hj_S, hj_S_dense, hS_comm⟩
  have hX_open : ∃ (U : Scheme.{u}) (i : yoneda.obj U ⟶ XAlg.left.obj)
      (j : yoneda.obj U ⟶ M.left.obj),
      Nonempty U ∧ (@IsOpenImmersion).presheaf i ∧ DenseRange (Points.map i) ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
      i ≫ p_alg.left.hom = j :=
    ⟨U_X, yoneda.map i_X, j_X, hU_X, MorphismProperty.relative_map hi_X,
      (schemePointsDenseRange_iff i_X).2 hi_X_dense, hj_X, hj_X_dense, hX_comm⟩
  have h_birat := birationalDenseOpen_comp nu_alg.left.hom p_alg.left.hom hS_open hX_open
  obtain ⟨U, iU, jU, hU, hiU, hiU_dense, hjU, hjU_dense, hUcomm⟩ := h_birat
  obtain ⟨iU, rfl⟩ := yoneda.map_surjective iU
  exact ⟨S, hS_over, hS_int, hS_norm, hS_sep, hS_lft, hS_qc, h_alg, hStack, hh_eq,
    hh_proper, U, iU, jU, hU, MorphismProperty.of_relative_map hiU,
    (schemePointsDenseRange_iff iU).1 hiU_dense, hjU, hjU_dense, hUcomm⟩

end HodgeAtoms.Stack
