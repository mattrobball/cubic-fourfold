module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a separated Deligne–Mumford stack `X` over an arbitrary base `S` and two objects
`a, b : h_T ⟶ X` with equal structure maps to `S`, the isomorphism algebraic space
`R.isomSpace ⟶ h_T` is represented by a scheme finite over `T`. -/
@[blueprint "finite_isom_space_of_separated_dm"]
theorem finite_isomSpace_of_separated_dm {S : Scheme.{u}} (X : StackOver S)
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) X.X)
    (hstr : X.str ((a.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      X.str ((b.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))
    (R : SpaceRep a b) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ T) (iso : yoneda.obj Z ≅ R.isomSpace),
      IsFinite f ∧ iso.hom ≫ R.isomToBase = yoneda.map f := by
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
  have hAlg : IsAlgebraicSpace R.isomSpace := relativeDiagonalTest_isomSpace_algebraic R
  have hProp : IsProperHom R.isomToBase :=
    ((dmFiniteTypeProperStacks_isSeparated_iff X).mp hSep).2 T a b hstr R
  have hDM' : dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X := hDM
  have hUnram := unramified_diagonal_of_dm X.X hDM' T a b R
  have hLoc := FiniteInertiaOfSeparated.etale_local_finite_presentation
    hAlg R.isomToBase hProp hUnram
  exact FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme hAlg R.isomToBase
    (fun e => by
      obtain ⟨V, v, hVaff, hvet, herange, hfin⟩ := hLoc e
      refine ⟨V, v, hVaff, hvet, herange, ?_⟩
      have : IsAffine V := hVaff
      have hGV : IsAlgebraicSpace (Limits.pullback R.isomToBase (yoneda.map v)) :=
        isAlgebraicSpace_pullback R.isomToBase (yoneda.map v) hAlg
          (IsAlgebraicSpace.yoneda_obj V) (IsAlgebraicSpace.yoneda_obj T)
      have hSepV : IsSeparatedHom (Limits.pullback.snd R.isomToBase (yoneda.map v)) :=
        hsep_pullback R.isomToBase hProp.1 v
      exact FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
        hGV _ hSepV hfin)

end HodgeAtoms.Stack
