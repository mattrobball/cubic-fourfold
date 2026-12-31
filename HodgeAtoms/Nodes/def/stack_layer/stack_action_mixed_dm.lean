module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_quotient
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.cover
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.unramified_descent
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.closed_compose
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.proper_descent_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.ClosedImmersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory AlgebraicGeometry
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- A mixed quotient of a separated finite-type Deligne–Mumford stack over a field
by a torsor with separated finite-type base has the same three properties. -/
@[blueprint "stack_action_mixed_dm"]
theorem stackActionMixedQuotient_isSeparatedFiniteTypeDM {k : Type u} [Field k]
    {S : Scheme.{u}} (hS : S = Spec (CommRingCat.of k))
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) [IsSeparated B.hom] [LocallyOfFiniteType B.hom] [QuasiCompact B.hom]
    (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (hX : let Y := StackOver.ofSlice X.val X.property.1 X.property.2
      IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y) :
    let M := stackActionMixedQuotient G X A B P
    IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M := by
  obtain ⟨hDM, hSep, hFT⟩ := hX
  intro M
  have hY : IsAlgebraicStack (StackOver.ofSlice X.val X.property.1 X.property.2).X :=
    hDM.isAlgebraicStack
  obtain ⟨V⟩ := stackActionMixedQuotient_nonempty_smoothAtlas G X A B P hY
  have hM : IsAlgebraicStack M.X := SmoothAtlas.isAlgebraicStack M.X V
  have : CompactSpace S := by subst hS; infer_instance
  have : QuasiSeparatedSpace S := by subst hS; infer_instance
  refine ⟨?_, ?_, stackActionMixedQuotient_isFiniteTypeStack G X A B P hM hFT⟩
  · refine etale_atlas_of_unramified_diagonal M.X hM (fun T a b R => ?_)
    obtain ⟨Z, z, q₀, T', w, x, y, hz, hq₀, haff, hflat, hlfp, hsurj, -, hR⟩ :=
      stackActionMixed_isom_cover hS G X A B P hM a b R
    obtain ⟨R₁, -⟩ := (hY.diagonal _ x).2.2 _ y
    obtain ⟨π₁, h₁, h₂⟩ := unramified_diagonal_of_dm _ hDM T' x y R₁
    obtain ⟨f, hf⟩ := hR R₁
    have hpres : (π₁.a ≫ f.inv) ≫ Limits.pullback.snd q₀ (yoneda.map w) =
        π₁.a ≫ R₁.isomToBase := by
      rw [Category.assoc, ← hf, Iso.inv_hom_id_assoc]
    have hsq : IsPullback (𝟙 (yoneda.obj π₁.U)) (π₁.a ≫ f.inv) π₁.a f.hom :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]⟩
    have het : MorphismProperty.presheaf @Etale (π₁.a ≫ f.inv) :=
      (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
        hsq π₁.isEtaleAtlas.etale
    have hsu : MorphismProperty.presheaf @Surjective (π₁.a ≫ f.inv) :=
      (MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective)
        (F := yoneda)).of_isPullback hsq π₁.isEtaleAtlas.surjective
    obtain ⟨π, hu, hl⟩ := exists_unramified_etalePresentation_of_fppf
      (relativeDiagonalTest_isomSpace_algebraic R) q₀ w
      ⟨⟨π₁.U, π₁.a ≫ f.inv, het, hsu⟩, by
        change FormallyUnramified (yoneda.preimage ((π₁.a ≫ f.inv) ≫ Limits.pullback.snd _ _)) ∧
          LocallyOfFiniteType (yoneda.preimage ((π₁.a ≫ f.inv) ≫ Limits.pullback.snd _ _))
        rw [hpres]
        exact ⟨h₁, h₂⟩⟩
    refine ⟨π, ?_⟩
    have hcomp : yoneda.preimage (π.a ≫ R.isomToBase) = yoneda.preimage (π.a ≫ q₀) ≫ z := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage, Category.assoc, hq₀]
    rw [hcomp]
    have : FormallyUnramified z :=
      ((Stacks.AlgebraicGeometry.unramified_iff_locallyOfFiniteType_and_formallyUnramified z).1
        (Stacks.AlgebraicGeometry.unramified_of_isClosedImmersion z)).2
    exact ⟨MorphismProperty.comp_mem @FormallyUnramified _ _ hu this, inferInstance⟩
  · refine (dmFiniteTypeProperStacks_isSeparated_iff M).2 ⟨hM, fun T a b _ R => ?_⟩
    obtain ⟨Z, z, q₀, T', w, x, y, hz, hq₀, haff, hflat, hlfp, hsurj, hstr, hR⟩ :=
      stackActionMixed_isom_cover hS G X A B P hM a b R
    obtain ⟨R₁, -⟩ := (hY.diagonal _ x).2.2 _ y
    have hp : IsProperHom R₁.isomToBase :=
      ((dmFiniteTypeProperStacks_isSeparated_iff _).1 hSep).2 T' x y hstr R₁
    obtain ⟨f, hf⟩ := hR R₁
    have h1 : IsPullback f.inv R₁.isomToBase (Limits.pullback.snd q₀ (yoneda.map w)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← hf, Iso.inv_hom_id_assoc]⟩
    have h2 := h1.paste_horiz (IsPullback.of_hasPullback q₀ (yoneda.map w))
    rw [Category.id_comp] at h2
    have h3 : IsProperHom q₀ :=
      isProperHom_of_isPullback_fppf w _ (relativeDiagonalTest_isomSpace_algebraic R) q₀ _
        (relativeDiagonalTest_isomSpace_algebraic R₁) R₁.isomToBase
        (f.inv ≫ Limits.pullback.fst q₀ (yoneda.map w)) h2 hp
    rw [← hq₀]
    exact isProperHom_comp_yoneda_map q₀ z (relativeDiagonalTest_isomSpace_algebraic R) h3

end HodgeAtoms.Stack
