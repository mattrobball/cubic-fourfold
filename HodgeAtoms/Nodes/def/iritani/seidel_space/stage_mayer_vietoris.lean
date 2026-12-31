module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap

public section

open CategoryTheory

namespace HodgeAtoms

/-- Mayer-Vietoris gluing in degree `j+1`: if the restriction from the first open set to the
intersection is surjective in degree `j`, then pairs of classes in degree `j+1` agreeing on the
intersection come from exactly one class on the whole space. -/
@[blueprint "stage_mayer_vietoris_gluing"]
theorem existsUnique_singularCohomologyMayerVietoris {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {j : ℕ}
    (hsurj : ∀ w :
      ↥((TopCat.of ↥(U ∩ V)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j),
      ∃ u : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j),
        TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) j u = w)
    {α : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))}
    {β : ↥((TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))}
    (hagree : TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) (j + 1) α =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) (j + 1) β) :
    ∃! γ : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)),
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) (j + 1) γ = α ∧
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal V)) (j + 1) γ =
          β := by
  classical
  -- The pair `(α, β)` as an element of the biproduct, with annotated inclusions.
  set x₂ : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
      (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) :=
    (Limits.biprod.inl :
      (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⟶
        (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) α +
    (Limits.biprod.inr :
      (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⟶
        (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) β
    with hx₂
  -- Elementwise forms of the Mayer-Vietoris component lemmas.
  have hinl : ∀ z : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (j + 1)),
      TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        U V (j + 1)
        ((Limits.biprod.inl :
          (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⟶
            (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
              (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) z) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) (j + 1) z :=
    fun z => ConcreteCategory.congr_hom
      (TopCat.inl_singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) U V (j + 1)) z
  have hinl_j : ∀ z : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j),
      TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        U V j
        ((Limits.biprod.inl :
          (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j ⟶
            (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j ⊞
              (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) z) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) j z :=
    fun z => ConcreteCategory.congr_hom
      (TopCat.inl_singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) U V j) z
  have hinr : ∀ z : ↥((TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (j + 1)),
      TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        U V (j + 1)
        ((Limits.biprod.inr :
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⟶
            (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
              (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) z) =
      (-TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) (j + 1)) z :=
    fun z => ConcreteCategory.congr_hom
      (TopCat.inr_singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) U V (j + 1)) z
  have hfst_to : ∀ γ : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)),
      (Limits.biprod.fst :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))
        (TopCat.singularCohomologyMayerVietorisToBiprod (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          U V (j + 1) γ) =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) (j + 1) γ :=
    fun γ => ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisToBiprod_fst (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) U V (j + 1)) γ
  have hsnd_to : ∀ γ : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)),
      (Limits.biprod.snd :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))
        (TopCat.singularCohomologyMayerVietorisToBiprod (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          U V (j + 1) γ) =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal V)) (j + 1) γ :=
    fun γ => ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisToBiprod_snd (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) U V (j + 1)) γ
  have hfst_inl : ∀ z : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (j + 1)),
      (Limits.biprod.fst :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))
        ((Limits.biprod.inl :
          (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⟶
            (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
              (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) z) =
      z := fun z => ConcreteCategory.congr_hom Limits.biprod.inl_fst z
  have hfst_inr : ∀ z : ↥((TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (j + 1)),
      (Limits.biprod.fst :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))
        ((Limits.biprod.inr :
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⟶
            (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
              (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) z) =
      0 := fun z => by
    have h := ConcreteCategory.congr_hom (Limits.biprod.inr_fst
      (X := (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))
      (Y := (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))) z
    simpa using h
  have hsnd_inl : ∀ z : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (j + 1)),
      (Limits.biprod.snd :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))
        ((Limits.biprod.inl :
          (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⟶
            (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
              (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) z) =
      0 := fun z => by
    have h := ConcreteCategory.congr_hom (Limits.biprod.inl_snd
      (X := (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))
      (Y := (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))) z
    simpa using h
  have hsnd_inr : ∀ z : ↥((TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (j + 1)),
      (Limits.biprod.snd :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1))
        ((Limits.biprod.inr :
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⟶
            (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
              (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) z) =
      z := fun z => ConcreteCategory.congr_hom Limits.biprod.inr_snd z
  have hfst_x : (Limits.biprod.fst :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) x₂ =
      α := by
    rw [hx₂, map_add, hfst_inl α, hfst_inr β, add_zero]
  have hsnd_x : (Limits.biprod.snd :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) x₂ =
      β := by
    rw [hx₂, map_add, hsnd_inl α, hsnd_inr β, zero_add]
  have h0 : TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) U V (j + 1) x₂ = 0 := by
    rw [hx₂, map_add, hinl α, hinr β, hagree]
    simp
  obtain ⟨γ, hγ⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.singularCohomologyMayerVietoris_exact₂ (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      hU hV hUV (j + 1)) x₂ h0
  have hγU : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) (j + 1)
      γ = α := by
    rw [← hfst_to γ, hγ, hfst_x]
  have hγV : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal V)) (j + 1)
      γ = β := by
    rw [← hsnd_to γ, hγ, hsnd_x]
  refine ⟨γ, ⟨hγU, hγV⟩, fun γ' hγ' => ?_⟩
  -- Uniqueness: the difference is a connecting image, hence zero by surjectivity.
  have biprod_ext_elements : ∀ {z w : ↥((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (j + 1) ⊞ (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (j + 1))},
      (Limits.biprod.fst :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) z =
        (Limits.biprod.fst :
          ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
            (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
          (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) w →
      (Limits.biprod.snd :
        ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
        (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) z =
        (Limits.biprod.snd :
          ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1) ⊞
            (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) ⟶
          (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j + 1)) w →
      z = w := by
    intro z w hz1 hz2
    have h : (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ z) :
        (ModuleCat.of ℂ ℂ) ⟶ ((TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (j + 1) ⊞ (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (j + 1))) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ w) := by
      apply Limits.biprod.hom_ext <;> ext r <;> simp [hz1, hz2]
    have h1 := ConcreteCategory.congr_hom h 1
    simpa using h1
  have hγ'2 : TopCat.singularCohomologyMayerVietorisToBiprod (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) U V (j + 1) γ' = x₂ := by
    apply biprod_ext_elements
    · rw [hfst_to γ', hγ'.1, hfst_x]
    · rw [hsnd_to γ', hγ'.2, hsnd_x]
  have hdiff : TopCat.singularCohomologyMayerVietorisToBiprod (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) U V (j + 1) (γ - γ') = 0 := by
    rw [map_sub, hγ, hγ'2, sub_self]
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.singularCohomologyMayerVietoris_exact₁ (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      hU hV hUV j (j + 1) rfl) (γ - γ') hdiff
  obtain ⟨u, hu⟩ := hsurj w
  have hδ0 : TopCat.singularCohomologyMayerVietorisδ (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) hU hV hUV j (j + 1) rfl
      (TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) U V j
        ((Limits.biprod.inl :
          (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j ⟶
            (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j ⊞
              (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) u)) = 0 := by
    have h := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisFromBiprod_δ (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) hU hV hUV j (j + 1) rfl)
      ((Limits.biprod.inl :
        (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j ⟶
          (TopCat.of ↥U).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j ⊞
            (TopCat.of ↥V).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) u)
    exact h
  rw [hinl_j u, hu] at hδ0
  rw [hw] at hδ0
  exact (sub_eq_zero.1 hδ0).symm

end HodgeAtoms
