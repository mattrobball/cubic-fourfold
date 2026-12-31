module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective

/-! # Lifting points to representing spaces, and lifts to a smooth atlas -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An object of `h_U ×_G h_T` over a scheme `K` is a map from `h_K` to the representing space
whose two projections are the maps of schemes underlying the object. -/
theorem SpaceRep.exists_map_of_iso {G : SchPseudofunctor.{u}} {U T K : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a t)
    (k : K ⟶ U) (l : K ⟶ T)
    (θ : (a.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ≅
      (t.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk l))) :
    ∃ s : yoneda.obj K ⟶ R.space, s ≫ R.toSource = yoneda.map k ∧ s ≫ R.toBase = yoneda.map l := by
  let c : CategoricalPullback (a.app ⟨op K⟩).toFunctor (t.app ⟨op K⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk k), ULift.up (Discrete.mk l), θ⟩
  obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).1 (R.pointOf_objOf _)
  refine ⟨yonedaEquiv.symm (R.pointOf c), ?_, ?_⟩
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map, SpaceRep.toSource_app,
      ← SpaceRep.objOf_eq]
    exact hom_eq (yoneda.obj U) e.hom.fst
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map, SpaceRep.toBase_app]
    exact hom_eq (yoneda.obj T) e.hom.snd

/-- A map from a scheme to a presheaf with an étale presentation lifts to the presentation after
an étale surjective base change. -/
theorem EtalePresentation.exists_etale_surjective_lift {F : SchemePresheaf.{u}}
    (π : EtalePresentation F) {T : Scheme.{u}} (s : yoneda.obj T ⟶ F) :
    ∃ (W : Scheme.{u}) (w : W ⟶ T) (v : W ⟶ π.U),
      Etale w ∧ Surjective w ∧ yoneda.map v ≫ π.a = yoneda.map w ≫ s := by
  obtain ⟨W, w, fst, hpb⟩ := π.isEtaleAtlas.etale.1 s
  refine ⟨W, w, yoneda.preimage fst, π.isEtaleAtlas.etale.2 s fst w hpb,
    π.isEtaleAtlas.surjective.2 s fst w hpb, ?_⟩
  rw [yoneda.map_preimage]
  exact hpb.w

/-- Two lifts to a smooth atlas of one object are simultaneously locally of finite type. -/
theorem locallyOfFiniteType_of_smooth_lifts {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a) (b b' : T ⟶ U) [LocallyOfFiniteType b]
    (θ : (a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk b)) ≅
      (a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk b'))) :
    LocallyOfFiniteType b' := by
  obtain ⟨R, π, hπ⟩ := ha.2.2 U a
  obtain ⟨s, hs, hs'⟩ := R.exists_map_of_iso b b' θ
  obtain ⟨W, w, v, _, _, hv⟩ := π.exists_etale_surjective_lift s
  let α : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  let β : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toBase)
  have hβ : Smooth β := hπ
  have hα : v ≫ α = w ≫ b := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, ← Category.assoc, hv,
      Category.assoc, hs]
  have hβ' : v ≫ β = w ≫ b' := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, ← Category.assoc, hv,
      Category.assoc, hs']
  have : LocallyOfFiniteType (v ≫ α) := by rw [hα]; infer_instance
  have : LocallyOfFiniteType v := locallyOfFiniteType_of_comp v α
  have h : LocallyOfFiniteType (w ≫ b') := by rw [← hβ']; infer_instance
  exact lft_descends_along_flat_lfp_surjective w b' h

end HodgeAtoms.Stack
