module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_transport_second
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import Mathlib.CategoryTheory.MorphismProperty.Representable

/-! # Local finite presentation of a representing space descends along a smooth atlas -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Being given by a morphism of schemes with a property `P` on some étale presentation does not
change along an isomorphism over the base. -/
theorem holdsViaSome_of_iso_over {P : MorphismProperty Scheme.{u}}
    {X Y : SchemePresheaf.{u}} {T : Scheme.{u}} (e : X ≅ Y) {q : X ⟶ yoneda.obj T}
    {q' : Y ⟶ yoneda.obj T} (h : e.hom ≫ q' = q) (hq : HoldsViaSome P q) : HoldsViaSome P q' := by
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists q).mp hq
  refine (holdsViaSome_iff_exists q').mpr ⟨⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩, ?_⟩
  have h2 : (π.a ≫ e.hom) ≫ q' = π.a ≫ q :=
    (Category.assoc _ _ _).trans (congrArg (π.a ≫ ·) h)
  exact (congrArg (fun m => P (yoneda.preimage m)) h2).mpr hπ

/-- Let `φ : Q ⟶ R` be a morphism of algebraic spaces whose base change to every scheme is smooth
and surjective on an étale presentation, and `b : R ⟶ h_T`. If `φ ≫ b` is locally of finite
presentation on some étale presentation of `Q`, then `b` is so on some étale presentation of `R`. -/
theorem holdsViaSome_lfp_of_smooth_cover {Q R : SchemePresheaf.{u}} {T : Scheme.{u}}
    (hQ : IsAlgebraicSpace Q) (hR : IsAlgebraicSpace R) (φ : Q ⟶ R) (b : R ⟶ yoneda.obj T)
    (hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ R),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ Q) (q : W ⟶ yoneda.obj Z), IsPullback k q φ z ∧
        (HoldsViaSome @Smooth q ∧ HoldsViaSome @Surjective q))
    (h : HoldsViaSome @LocallyOfFinitePresentation (φ ≫ b)) :
    HoldsViaSome @LocallyOfFinitePresentation b := by
  obtain ⟨E, z, hz⟩ := hR.exists_etaleAtlas
  obtain ⟨W, k, q, hpb, hqs, hqj⟩ := hφ E z
  have hW : IsAlgebraicSpace W := IsAlgebraicSpace.of_iso hpb.isoPullback.symm
    (isAlgebraicSpace_pullback φ z hQ (IsAlgebraicSpace.yoneda_obj E) hR)
  obtain ⟨πW, hπW⟩ := (holdsViaSome_iff_exists q).mp hqs
  have hπWj : Surjective (yoneda.preimage (πW.a ≫ q)) :=
    (holdsViaEvery_iff_forall q).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) hW q).mp hqj) πW
  obtain ⟨πQ, hπQ⟩ := (holdsViaSome_iff_exists _).mp h
  have hst := MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)
  haveI : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  haveI : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have hg : MorphismProperty.presheaf @Etale (πW.a ≫ k) :=
    MorphismProperty.comp_mem _ _ _ πW.isEtaleAtlas.etale (hst.of_isPullback hpb.flip hz.etale)
  have hrep := πQ.isEtaleAtlas.relativelyRepresentable
  have hfst : Etale (hrep.fst' (πW.a ≫ k)) :=
    MorphismProperty.of_relative_map (hst.of_isPullback (hrep.isPullback' (πW.a ≫ k)).flip hg)
  have hsnd : Etale (hrep.snd (πW.a ≫ k)) := πQ.isEtaleAtlas.etale_snd _
  have hsndj : Surjective (hrep.snd (πW.a ≫ k)) := πQ.isEtaleAtlas.surjective_snd _
  have hπW' : Smooth (yoneda.preimage (πW.a ≫ q)) := hπW
  have hπQ' : LocallyOfFinitePresentation (yoneda.preimage (πQ.a ≫ φ ≫ b)) := hπQ
  have heq : (hrep.snd (πW.a ≫ k) ≫ yoneda.preimage (πW.a ≫ q)) ≫ yoneda.preimage (z ≫ b) =
      hrep.fst' (πW.a ≫ k) ≫ yoneda.preimage (πQ.a ≫ φ ≫ b) := by
    apply yoneda.map_injective
    have h1 : yoneda.map (hrep.fst' (πW.a ≫ k)) ≫ πQ.a =
        yoneda.map (hrep.snd (πW.a ≫ k)) ≫ πW.a ≫ k := (hrep.isPullback' (πW.a ≫ k)).w
    simp only [yoneda.map_comp, yoneda.map_preimage, Category.assoc] at h1 ⊢
    refine Eq.trans ?_ ((congrArg (· ≫ φ ≫ b) h1.symm).trans (Category.assoc _ _ _))
    simp only [Category.assoc]
    exact congrArg (fun m => yoneda.map (hrep.snd (πW.a ≫ k)) ≫ πW.a ≫ m)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) hpb.w.symm)).trans
        (Category.assoc _ _ _))
  have hcomp : LocallyOfFinitePresentation
      ((hrep.snd (πW.a ≫ k) ≫ yoneda.preimage (πW.a ≫ q)) ≫ yoneda.preimage (z ≫ b)) := by
    rw [heq]
    infer_instance
  exact (holdsViaSome_iff_exists b).mpr ⟨⟨E, z, hz⟩,
    LocallyOfFinitePresentation.of_comp_surjective
      (hrep.snd (πW.a ≫ k) ≫ yoneda.preimage (πW.a ≫ q)) (yoneda.preimage (z ≫ b))⟩

/-- Let `A` be a smooth atlas of `F`, let `p : F ⟶ G`, and let `R` represent the 2-fibre product
of `p` and `t : h_T ⟶ G`, and let `t'` be isomorphic to `t`. If some algebraic space representing
the 2-fibre product of the composite of the atlas with `p` and `t'` is locally of finite
presentation over `T`, on an étale presentation, then so is `R`. -/
theorem spaceRep_lfp_of_smoothAtlas {F G : SchPseudofunctor.{u}} (p : F ⟶ G) (A : SmoothAtlas F)
    {T : Scheme.{u}} {t' t : (schemeStack T).toSchPseudofunctor ⟶ G} (i : t' ≅ t)
    (Q₀ : SpaceRep (A.map ≫ p) t') (hQ₀ : HoldsViaSome @LocallyOfFinitePresentation Q₀.toBase)
    (R : SpaceRep p t) : HoldsViaSome @LocallyOfFinitePresentation R.toBase := by
  have hA : IsRepresentableWith
      (fun _ _ q => HoldsViaSome @Smooth q ∧ HoldsViaSome @Surjective q) A.map := by
    refine ⟨A.isSmooth.1, A.isSmooth.2.1, fun T' t' => ?_⟩
    obtain ⟨R₁, hR₁⟩ := A.isSmooth.2.2 T' t'
    obtain ⟨R₂, hR₂⟩ := A.isSurjective.2.2 T' t'
    obtain ⟨e, he⟩ := space_representation_iso_over_base R₂ R₁
    exact ⟨R₁, hR₁, holdsViaSome_of_iso_over e he hR₂⟩
  obtain ⟨Q, φ, hQ, hφ⟩ := spaceRep_vcomp_of_representable A.map p t hA R
  obtain ⟨Q₁, σ, hσ⟩ := spaceRep_transport_second i Q₀
  have hQ₁ : HoldsViaSome @LocallyOfFinitePresentation Q₁.toBase :=
    holdsViaSome_of_iso_over σ.symm ((Iso.inv_comp_eq σ).mpr hσ.symm) hQ₀
  obtain ⟨e, he⟩ := space_representation_iso_over_base Q₁ Q
  refine holdsViaSome_lfp_of_smooth_cover Q.isAlgebraicSpace R.isAlgebraicSpace φ R.toBase hφ ?_
  rw [← hQ]
  exact holdsViaSome_of_iso_over e he hQ₁

end HodgeAtoms.Stack
