module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# Comparison of the small étale site of a scheme with the étale site of its stack

New-layer restatement (over all schemes of a universe `u`, no base) of the old file
`…etale_site_cohomology/scheme_etale_comparison.lean` and its nodes
`representable_morphism_etale_iff` and `abelian_sheaf_cohomology_equivalence` (stated there for
`ℂ`-schemes at universe 0; nothing in them uses the complex numbers).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasExt.standard

/-- For every morphism of schemes `f : U ⟶ S`, `f` is étale exactly when the induced morphism of
algebraic spaces `h_U ⟶ h_S` is étale. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_etale_comparison.representable_morphism_etale_iff"]
theorem schemeYoneda_morphism_isEtale_iff (S : Scheme.{u}) :
    ∀ (U : Scheme.{u}) (f : U ⟶ S), Etale f ↔ IsEtaleSpaceHom (AlgSpace.ofScheme.map f) := by
  intro U f
  constructor
  · intro hf
    refine isEtaleSpaceHom_of_isPullback (AlgSpace.ofScheme.map f) (fun T t => ?_)
    let t' : T ⟶ S := yoneda.preimage t
    have ht : yoneda.map t' = t := yoneda.map_preimage t
    refine ⟨yoneda.obj (Limits.pullback f t'), IsAlgebraicSpace.yoneda_obj _,
      yoneda.map (Limits.pullback.fst f t'), yoneda.map (Limits.pullback.snd f t'), ?_, ?_⟩
    · rw [← ht]
      exact IsPullback.of_isLimit_cone
        (Limits.isLimitOfPreserves yoneda (Limits.limit.isLimit (Limits.cospan f t')))
    · rw [holdsViaSome_etale_iff_scheme_etale_component (Limits.pullback.snd f t')]
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback f t') hf
  · intro h
    obtain ⟨_, _, hrep⟩ := (isEtaleSpaceHom_iff _).1 h
    obtain ⟨R, hR⟩ := hrep S (Pseudofunctor.StrongTrans.id ((schemeStack S).toSchPseudofunctor))
    obtain ⟨k, hpb⟩ := R.exists_isPullback
    have hfact : k ≫ yoneda.map f = R.toBase := by
      have hw : k ≫ yoneda.map f = R.toBase ≫ 𝟙 (yoneda.obj S) := hpb.w
      rw [Category.comp_id] at hw
      exact hw
    obtain ⟨π, hπ⟩ := hR
    have he : (hpb.isoIsPullback _ _ (IsPullback.id_horiz _)).hom = k := by
      have hfst := hpb.isoIsPullback_hom_fst _ _ (IsPullback.id_horiz _)
      simpa using hfst
    refine (holdsViaSome_etale_iff_scheme_etale_component f).1 ⟨⟨π.U,
      π.a ≫ (hpb.isoIsPullback _ _ (IsPullback.id_horiz _)).hom,
      π.isEtaleAtlas.comp_iso (hpb.isoIsPullback _ _ (IsPullback.id_horiz _))⟩, ?_⟩
    have hpp : (π.a ≫ (hpb.isoIsPullback _ _ (IsPullback.id_horiz _)).hom) ≫ yoneda.map f =
        π.a ≫ R.toBase :=
      (Category.assoc π.a _ _).trans
        ((congrArg (fun m => π.a ≫ m)
          (congrArg (fun n : R.space ⟶ (AlgSpace.ofScheme.obj U).obj => n ≫ yoneda.map f) he)).trans
          (congrArg (fun n : R.space ⟶ yoneda.obj S => π.a ≫ n) hfact))
    show Etale (yoneda.preimage
      ((π.a ≫ (hpb.isoIsPullback _ _ (IsPullback.id_horiz _)).hom) ≫ yoneda.map f))
    rwa [hpp]



end HodgeAtoms.Stack
