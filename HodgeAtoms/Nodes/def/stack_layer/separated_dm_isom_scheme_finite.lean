module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- For two morphisms `a b : h_W ⟶ Z` over `W` to a separated Deligne-Mumford stack over a field,
with the same structure map at the identity, the presheaf of isomorphisms between `a` and `b` is
represented by a scheme finite over `W`. -/
@[blueprint "separated_dm_isom_scheme_finite"]
theorem exists_finite_isomScheme {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (W' : Scheme.{u}) (a' b' : StackInGroupoids.Hom (schemeStack W') Z.X)
    (hS2 : Z.str ((a'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W'))) =
      Z.str ((b'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W')))) :
    ∃ (I : Scheme.{u}) (f : I ⟶ W'), IsFinite f ∧
      ∃ e : yoneda.obj I ≅ StacksBridge.isomPointwise a' b',
        e.hom ≫ StacksBridge.isomPointwiseToBase a' b' = yoneda.map f := by
  have hrepa := scheme_to_DMStack_representable (X := Z.X) hDM W' a'
  obtain ⟨-, -, hR0exists⟩ := hrepa
  obtain ⟨R0, -⟩ := hR0exists W' b'
  -- Separatedness of presheaf maps is stable under base change.
  have hsep_pullback : ∀ {E : Scheme.{u}} {F : SchemePresheaf.{u}}
      (q : F ⟶ yoneda.obj E), IsSeparatedHom q → ∀ {V' : Scheme.{u}} (v : V' ⟶ E),
      IsSeparatedHom (Limits.pullback.snd q (yoneda.map v)) := by
    intro E F q hsep V' v
    have hk : IsPullback (Limits.pullback.fst q (yoneda.map v))
        (Limits.pullback.snd q (yoneda.map v)) q (yoneda.map v) :=
      IsPullback.of_hasPullback q (yoneda.map v)
    have hcart : IsPullback (Limits.pullback.fst q (yoneda.map v))
        (Limits.pullback.diagonal (Limits.pullback.snd q (yoneda.map v)))
        (Limits.pullback.diagonal q)
        (Limits.pullback.map _ _ _ _
          (Limits.pullback.fst q (yoneda.map v)) (Limits.pullback.fst q (yoneda.map v))
          (yoneda.map v) hk.w.symm hk.w.symm) := by
      have e₁ : Limits.pullback.map _ _ _ _
            (Limits.pullback.fst q (yoneda.map v)) (Limits.pullback.fst q (yoneda.map v))
            (yoneda.map v) hk.w.symm hk.w.symm ≫ Limits.pullback.fst _ _ =
          Limits.pullback.fst _ _ ≫
            Limits.pullback.fst q (yoneda.map v) := Limits.pullback.lift_fst _ _ _
      have e₂ : Limits.pullback.map _ _ _ _
            (Limits.pullback.fst q (yoneda.map v)) (Limits.pullback.fst q (yoneda.map v))
            (yoneda.map v) hk.w.symm hk.w.symm ≫ Limits.pullback.snd _ _ =
          Limits.pullback.snd _ _ ≫
            Limits.pullback.fst q (yoneda.map v) := Limits.pullback.lift_snd _ _ _
      refine ⟨⟨by apply Limits.pullback.hom_ext <;> simp [e₁, e₂]⟩,
        ⟨Limits.PullbackCone.IsLimit.mk _ (fun c => c.snd ≫ Limits.pullback.fst _ _) ?_ ?_ ?_⟩⟩
      · intro c
        simpa [e₁] using (c.condition =≫ Limits.pullback.fst _ _).symm
      · intro c
        have h₁ := c.condition =≫ Limits.pullback.fst _ _
        have h₂ := c.condition =≫ Limits.pullback.snd _ _
        simp [e₁, e₂] at h₁ h₂
        apply Limits.pullback.hom_ext
        · simp
        · simp only [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
          apply hk.hom_ext
          · rw [Category.assoc, Category.assoc, ← h₁, ← h₂]
          · simp [Limits.pullback.condition]
      · intro c l _ h₂
        rw [← h₂]
        simp
    rw [isSeparatedHom_iff]
    have : (MorphismProperty.presheaf
        @AlgebraicGeometry.IsClosedImmersion.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
        (P := @AlgebraicGeometry.IsClosedImmersion.{u})
    exact MorphismProperty.of_isPullback hcart ((isSeparatedHom_iff q).mp hsep)
  have hA : ∃ (Zc : Scheme.{u}) (fZ : Zc ⟶ W') (eZ : yoneda.obj Zc ≅ R0.isomSpace),
      IsFinite fZ ∧ eZ.hom ≫ R0.isomToBase = yoneda.map fZ := by
    have hAlg : IsAlgebraicSpace R0.isomSpace := relativeDiagonalTest_isomSpace_algebraic R0
    have hProp : IsProperHom R0.isomToBase :=
      ((dmFiniteTypeProperStacks_isSeparated_iff Z).mp hSep).2 W' a' b' (by
        rw [StacksBridge.mapObj_eq] at hS2
        exact hS2) R0
    have hDM' : dmFiniteTypeProperStacks.IsDeligneMumfordStack Z.X := hDM
    have hUnram := unramified_diagonal_of_dm Z.X hDM' W' a' b' R0
    have hLoc := FiniteInertiaOfSeparated.etale_local_finite_presentation
      hAlg R0.isomToBase hProp hUnram
    obtain ⟨Zc, fZ, eZ, hfinZ, hfZ⟩ :=
      FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme hAlg R0.isomToBase
        (fun e => by
          obtain ⟨V, v, hVaff, hvet, herange, hfin⟩ := hLoc e
          refine ⟨V, v, hVaff, hvet, herange, ?_⟩
          have : IsAffine V := hVaff
          have hGV : IsAlgebraicSpace
              (Limits.pullback R0.isomToBase (yoneda.map v)) :=
            pullback_is_algebraic_space hAlg (IsAlgebraicSpace.yoneda_obj W')
              R0.isomToBase V (yoneda.map v)
          have hSepV : IsSeparatedHom
              (Limits.pullback.snd R0.isomToBase (yoneda.map v)) :=
            hsep_pullback R0.isomToBase hProp.1 v
          exact FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
            hGV _ hSepV hfin)
    exact ⟨Zc, fZ, eZ, hfinZ, hfZ⟩
  obtain ⟨Zc, fZ, eZ, hfinZ, hfZ⟩ := hA
  obtain ⟨isoPW, hisoPW1, -⟩ := StacksBridge.isomSpace_iso_isomPointwise R0
  have hisoPWcompat : isoPW.hom ≫ StacksBridge.isomPointwiseToBase a' b' =
      R0.isomToBase := by
    ext b s
    obtain ⟨i, hi⟩ := hisoPW1 b s
    show (StacksBridge.isomPointwiseToBase a' b').app b (isoPW.hom.app b s) =
      R0.isomToBase.app b s
    rw [hi]
    exact StacksBridge.isomPointwiseToBase_app a' b' b _
  refine ⟨Zc, fZ, hfinZ, eZ ≪≫ isoPW, ?_⟩
  rw [Iso.trans_hom, Category.assoc, hisoPWcompat, hfZ]

end HodgeAtoms.Stack
