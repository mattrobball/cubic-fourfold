module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If two étale atlases of a presheaf see a map with an étale projection to `W'` and a smooth
projection to `W`, and a section of the étale projection lies over `f`, then `f` is smooth. -/
private theorem smooth_of_section_of_etale {Y : SchemePresheaf.{u}} {W W' : Scheme.{u}}
    (p₁ : Y ⟶ yoneda.obj W') (p₂ : Y ⟶ yoneda.obj W) (f : W' ⟶ W)
    (σ : yoneda.obj W' ⟶ Y) (hσ₁ : σ ≫ p₁ = 𝟙 _) (hσ₂ : σ ≫ p₂ = yoneda.map f)
    (h₁ : ∃ π : EtalePresentation Y, Etale (yoneda.preimage (π.a ≫ p₁)))
    (h₂ : ∃ π : EtalePresentation Y, Smooth (yoneda.preimage (π.a ≫ p₂))) :
    Smooth f := by
  obtain ⟨π₁, hq₁⟩ := h₁
  obtain ⟨π₂, hq₂⟩ := h₂
  let q₁ := yoneda.preimage (π₁.a ≫ p₁)
  let q₂ := yoneda.preimage (π₂.a ≫ p₂)
  have hq₁' : yoneda.map q₁ = π₁.a ≫ p₁ := yoneda.map_preimage _
  have hq₂' : yoneda.map q₂ = π₂.a ≫ p₂ := yoneda.map_preimage _
  have hr := π₁.isEtaleAtlas.relativelyRepresentable
  -- the two atlases over their fibre product
  let V := hr.pullback π₂.a
  let v₁ : V ⟶ π₁.U := hr.fst' π₂.a
  let v₂ : V ⟶ π₂.U := hr.snd π₂.a
  have hV : yoneda.map v₁ ≫ π₁.a = yoneda.map v₂ ≫ π₂.a := by
    have h := (hr.isPullback π₂.a).w
    rwa [show hr.fst π₂.a = yoneda.map v₁ from (yoneda.map_preimage _).symm] at h
  have hv₂ : Etale v₂ := π₁.isEtaleAtlas.etale_snd π₂.a
  have hflip : IsPullback (yoneda.map v₂) (yoneda.map v₁) π₂.a π₁.a := by
    have h := (hr.isPullback π₂.a).flip
    rwa [show hr.fst π₂.a = yoneda.map v₁ from (yoneda.map_preimage _).symm] at h
  have hv₁ : Etale v₁ := π₂.isEtaleAtlas.etale.property π₁.a _ _ hflip
  have hv₁s : Surjective v₁ := π₂.isEtaleAtlas.surjective.property π₁.a _ _ hflip
  -- the atlas pulled back along the section
  let W'' := hr.pullback σ
  let e₁ : W'' ⟶ W' := hr.snd σ
  let τ : W'' ⟶ π₁.U := hr.fst' σ
  have hτ : yoneda.map τ ≫ π₁.a = yoneda.map e₁ ≫ σ := by
    have h := (hr.isPullback σ).w
    rwa [show hr.fst σ = yoneda.map τ from (yoneda.map_preimage _).symm] at h
  have he₁ : Etale e₁ := π₁.isEtaleAtlas.etale_snd σ
  have he₁s : Surjective e₁ := π₁.isEtaleAtlas.surjective_snd σ
  have hτq : τ ≫ q₁ = e₁ := yoneda.map_injective (by
    rw [Functor.map_comp, hq₁', ← Category.assoc, hτ, Category.assoc, hσ₁, Category.comp_id])
  have hq₁e : Etale q₁ := hq₁
  have hτe : Etale τ := by
    have : Etale (τ ≫ q₁) := by rw [hτq]; exact he₁
    exact Stacks.AlgebraicGeometry.Etale.of_comp_right τ q₁
  -- the common cover
  let e₂ : pullback τ v₁ ⟶ W'' := pullback.fst τ v₁
  let m : pullback τ v₁ ⟶ V := pullback.snd τ v₁
  have hcond : e₂ ≫ τ = m ≫ v₁ := pullback.condition
  have hk : (e₂ ≫ e₁) ≫ f = (m ≫ v₂) ≫ q₂ := yoneda.map_injective (by
    calc yoneda.map ((e₂ ≫ e₁) ≫ f)
        = yoneda.map e₂ ≫ (yoneda.map e₁ ≫ σ) ≫ p₂ := by
          simp only [Functor.map_comp, Category.assoc, hσ₂]
      _ = yoneda.map (e₂ ≫ τ) ≫ π₁.a ≫ p₂ := by
          rw [← hτ]; simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map m ≫ (yoneda.map v₁ ≫ π₁.a) ≫ p₂ := by
          rw [hcond]; simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map ((m ≫ v₂) ≫ q₂) := by
          rw [hV]; simp only [Functor.map_comp, Category.assoc, hq₂'])
  have : Etale v₁ := hv₁
  have : Surjective v₁ := hv₁s
  have : Etale τ := hτe
  have : Etale e₂ := inferInstanceAs (Etale (pullback.fst τ v₁))
  have : Surjective e₂ := inferInstanceAs (Surjective (pullback.fst τ v₁))
  have : Etale m := inferInstanceAs (Etale (pullback.snd τ v₁))
  have : Etale e₁ := he₁
  have : Surjective e₁ := he₁s
  have : Etale v₂ := hv₂
  have : Etale (e₂ ≫ e₁) := inferInstance
  have : Surjective (e₂ ≫ e₁) := inferInstance
  have : Smooth q₂ := hq₂
  have : Smooth ((e₂ ≫ e₁) ≫ f) := by rw [hk]; infer_instance
  exact smooth_of_etale_surjective_comp _ _ _ (e₂ ≫ e₁) f inferInstance inferInstance
    inferInstance

/-- A morphism of schemes `f : W' → W` is smooth if its composite with a representable étale
map `x : h_W → F` is representable and smooth. -/
theorem smooth_of_smooth_comp_etaleRep {F : SchPseudofunctor.{u}} {W W' : Scheme.{u}}
    (x : (schemeStack W).toSchPseudofunctor.StrongTrans F) (f : W' ⟶ W)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (h : IsRepresentableWith (HoldsViaSome @Smooth) ((schemeStackMap f).vcomp x)) :
    Smooth f := by
  let g : (schemeStack W').toSchPseudofunctor.StrongTrans F := (schemeStackMap f).vcomp x
  obtain ⟨R', hR'⟩ := h.2.2 W x
  obtain ⟨R, hR⟩ := hx.2.2 W' g
  let S : SpaceRep x g := R'.swap
  have hS₁ : HoldsViaSome @Etale S.toBase := holdsViaSome_toBase_of_spaceRep_iso (R' := S) hR
  -- the smooth projection
  have hS₂ : ∃ π : EtalePresentation S.space, Smooth (yoneda.preimage (π.a ≫ S.toSource)) := by
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).1 hR'
    have e : R'.space = S.space := (SpaceRep.swap_space R').symm
    refine ⟨⟨π.U, π.a ≫ (eqToIso e).hom, π.isEtaleAtlas.comp_iso (eqToIso e)⟩, ?_⟩
    have : (π.a ≫ (eqToIso e).hom) ≫ S.toSource = π.a ≫ R'.toBase := by
      rw [show S.toSource = eqToHom (SpaceRep.swap_space R') ≫ R'.toBase from
        SpaceRep.swap_toSource R']
      simp
    rw [this]
    exact hπ
  -- the section
  let b : Scheme.{u}ᵒᵖ := op W'
  let w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨f⟩⟩
  let w' : (schemeStack W').toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨𝟙 W'⟩⟩
  have hw : w = ((schemeStackMap f).app ⟨b⟩).toFunctor.obj w' :=
    ULift.ext (Discrete.ext (Category.id_comp f).symm)
  let c : CategoricalPullback (x.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor :=
    ⟨w, w', eqToIso (congrArg (x.app ⟨b⟩).toFunctor.obj hw)⟩
  have := S.isEquivalence b
  let E := (S.equiv b).asEquivalence
  let s : S.space.obj b := (E.inverse.obj c).down.as
  let eps : (S.equiv b).obj (show ULift.{u + 1} (Discrete (S.space.obj b)) from ⟨⟨s⟩⟩) ≅ c :=
    E.counitIso.app c
  have hsb : S.toBase.app b s = 𝟙 W' := by
    rw [SpaceRep.toBase_app]
    exact hom_eq (yoneda.obj W') ((CategoricalPullback.π₂ _ _).mapIso eps).hom
  have hss : S.toSource.app b s = f := by
    rw [SpaceRep.toSource_app]
    exact hom_eq (yoneda.obj W) ((CategoricalPullback.π₁ _ _).mapIso eps).hom
  let σ : yoneda.obj W' ⟶ S.space := yonedaEquiv.symm s
  have hσ₁ : σ ≫ S.toBase = 𝟙 _ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv.apply_symm_apply, hsb, yonedaEquiv_apply]
    rfl
  have hσ₂ : σ ≫ S.toSource = yoneda.map f := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv.apply_symm_apply, hss, yonedaEquiv_yoneda_map]
  exact smooth_of_section_of_etale S.toBase S.toSource f σ hσ₁ hσ₂
    ((holdsViaSome_iff_exists _).1 hS₁) hS₂

end HodgeAtoms.Stack
