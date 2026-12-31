module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import Mathlib.AlgebraicGeometry.Normalization

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

theorem isIso_toric_restrict_range {X X' : ToricVariety} (φ : X.X ⟶ X'.X)
    (g : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ⟶
      TauCeti.SplitTorus.groupScheme ℂ (Fin X'.rank))
    [IsIso g] [IsOpenImmersion X'.embedding.left]
    (hsq : X.embedding ≫ φ = (Grp.forget (Over 𝐒)).map g ≫ X'.embedding) :
    IsIso (φ.left ∣_ X'.embedding.left.opensRange) ∧
      ∀ x : X.X.left, φ.left x ∈ Set.range X'.embedding.left →
        x ∈ Set.range X.embedding.left := by
  haveI : IsIntegral X.X.left := X.integral
  haveI : IsIntegral X'.X.left := X'.integral
  haveI : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  have hsq_left : X.embedding.left ≫ φ.left =
      ((Grp.forget (Over 𝐒)).map g).left ≫ X'.embedding.left := by
    exact congrArg CommaMorphism.left hsq
  have hg_iso : IsIso ((Grp.forget (Over 𝐒)).map g).left := by
    infer_instance
  haveI := hg_iso
  have hg_surj : Function.Surjective ((Grp.forget (Over 𝐒)).map g).left :=
    (ConcreteCategory.bijective_of_isIso _).2
  set R := X'.embedding.left.opensRange with hRdef
  have hRcoe : (R : Set X'.X.left) = Set.range X'.embedding.left := rfl
  have hrng0 : Set.range (X.embedding.left ≫ φ.left) ⊆ Set.range X'.embedding.left := by
    rw [hsq_left]
    intro x hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨((Grp.forget (Over 𝐒)).map g).left t, rfl⟩
  let emb0 : (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X.left ⟶ R.toScheme :=
    IsOpenImmersion.lift R.ι (X.embedding.left ≫ φ.left) (by
      rw [Scheme.Opens.range_ι, hRcoe]
      exact hrng0)
  have hemb0 : emb0 ≫ R.ι = X.embedding.left ≫ φ.left := IsOpenImmersion.lift_fac _ _ _
  have hemb0oi : IsOpenImmersion emb0 := by
    haveI : IsOpenImmersion X'.embedding.left := X'.embedding_isOpenImmersion
    haveI : IsOpenImmersion ((Grp.forget (Over 𝐒)).map g).left :=
      AlgebraicGeometry.IsOpenImmersion.of_isIso _
    have h1 : IsOpenImmersion (emb0 ≫ R.ι) := by
      rw [hemb0, hsq_left]
      exact @IsOpenImmersion.comp _ _ _ ((Grp.forget (Over 𝐒)).map g).left
        X'.embedding.left (AlgebraicGeometry.IsOpenImmersion.of_isIso _)
        X'.embedding_isOpenImmersion
    exact IsOpenImmersion.of_comp emb0 R.ι
  haveI := hemb0oi
  have hemb0surj : Function.Surjective emb0.base := by
    intro y
    obtain ⟨t', ht'⟩ : ∃ t', X'.embedding.left t' = y.1 := by
      have hy : y.1 ∈ Set.range X'.embedding.left := by
        rw [← hRcoe]
        exact y.2
      exact hy
    obtain ⟨t, ht⟩ := hg_surj t'
    refine ⟨t, ?_⟩
    apply Subtype.ext
    have hpt : (emb0 t).1 = (X.embedding.left ≫ φ.left) t :=
      congrArg (fun k : Scheme.Hom _ _ => k.base t) hemb0
    rw [hpt, hsq_left]
    show X'.embedding.left (((Grp.forget (Over 𝐒)).map g).left t) = y.1
    rw [ht, ht']
  haveI : IsIso emb0 := isIso_of_isOpenImmersion_of_opensRange_eq_top emb0 (by
    ext x
    exact ⟨fun _ => trivial, fun _ => hemb0surj x⟩)
  have hrng1 : Set.range X.embedding.left ⊆ Set.range (φ.left ⁻¹ᵁ R).ι := by
    intro x hx
    obtain ⟨t, rfl⟩ := hx
    rw [Scheme.Opens.range_ι]
    show φ.left (X.embedding.left t) ∈ (R : Set X'.X.left)
    rw [hRcoe, ← Scheme.Hom.comp_apply, hsq_left]
    exact ⟨((Grp.forget (Over 𝐒)).map g).left t, rfl⟩
  let emb0φ : (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X.left ⟶
      (φ.left ⁻¹ᵁ R).toScheme :=
    IsOpenImmersion.lift (φ.left ⁻¹ᵁ R).ι X.embedding.left hrng1
  have hemb0φ : emb0φ ≫ (φ.left ⁻¹ᵁ R).ι = X.embedding.left :=
    IsOpenImmersion.lift_fac _ _ _
  have hemb0φoi : IsOpenImmersion emb0φ := by
    have h1 : IsOpenImmersion (emb0φ ≫ (φ.left ⁻¹ᵁ R).ι) := by
      rw [hemb0φ]
      exact X.embedding_isOpenImmersion
    exact IsOpenImmersion.of_comp emb0φ (φ.left ⁻¹ᵁ R).ι
  haveI := hemb0φoi
  have hemb0φφ : emb0φ ≫ (φ.left ∣_ R) = emb0 := by
    refine (cancel_mono R.ι).mp ?_
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hemb0φ, hemb0]
  have hge : ((Grp.forget (Over 𝐒)).map g).left ≫ X'.embedding.left =
      emb0 ≫ R.ι := by
    rw [← hsq_left, ← hemb0]
  let ψ : R.toScheme ⟶ (φ.left ⁻¹ᵁ R).toScheme :=
    IsOpenImmersion.lift (φ.left ⁻¹ᵁ R).ι (inv emb0 ≫ X.embedding.left) (by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      rw [Scheme.Opens.range_ι]
      show φ.left (X.embedding.left (inv emb0 y)) ∈ (R : Set X'.X.left)
      rw [hRcoe, ← Scheme.Hom.comp_apply, hsq_left]
      exact ⟨((Grp.forget (Over 𝐒)).map g).left (inv emb0 y), rfl⟩)
  have hψ : ψ ≫ (φ.left ⁻¹ᵁ R).ι = inv emb0 ≫ X.embedding.left :=
    IsOpenImmersion.lift_fac _ _ _
  have hψφ : ψ ≫ (φ.left ∣_ R) = 𝟙 _ := by
    refine (cancel_mono R.ι).mp ?_
    calc (ψ ≫ (φ.left ∣_ R)) ≫ R.ι
        = ψ ≫ (φ.left ⁻¹ᵁ R).ι ≫ φ.left := by
          rw [Category.assoc, morphismRestrict_ι]
      _ = inv emb0 ≫ X.embedding.left ≫ φ.left := by
          rw [← Category.assoc, hψ, Category.assoc]
      _ = R.ι := by
          rw [hsq_left, hge, ← Category.assoc (inv emb0) emb0 R.ι, IsIso.inv_hom_id,
            Category.id_comp]
      _ = 𝟙 _ ≫ R.ι := (Category.id_comp _).symm
  have hφψ : (φ.left ∣_ R) ≫ ψ = 𝟙 _ := by
    haveI : Nonempty (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X.left :=
      ⟨(1 : 𝟙_ (Over 𝐒) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).left (IsLocalRing.closedPoint ℂ)⟩
    haveI : Nonempty (φ.left ⁻¹ᵁ R) :=
      ⟨emb0φ ((1 : 𝟙_ (Over 𝐒) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).left (IsLocalRing.closedPoint ℂ))⟩
    haveI : IsIntegral (φ.left ⁻¹ᵁ R).toScheme :=
      isIntegral_of_isOpenImmersion (φ.left ⁻¹ᵁ R).ι
    have hdense : DenseRange emb0φ :=
      (emb0φ.isOpenEmbedding.isOpen_range).dense (Set.range_nonempty _)
    haveI : IsDominant emb0φ := ⟨hdense⟩
    have hsep : IsSeparated φ.left := by
      haveI : IsSeparated X'.X.hom := X'.separated
      haveI : IsSeparated (φ.left ≫ X'.X.hom) := by
        rw [Over.w φ]
        exact X.separated
      exact IsSeparated.of_comp φ.left X'.X.hom
    haveI := hsep
    refine ext_of_isDominant_of_isSeparated ((φ.left ⁻¹ᵁ R).ι ≫ φ.left) ?_ emb0φ ?_
    · calc ((φ.left ∣_ R) ≫ ψ) ≫ ((φ.left ⁻¹ᵁ R).ι ≫ φ.left)
          = (φ.left ∣_ R) ≫ inv emb0 ≫ X.embedding.left ≫ φ.left := by
            rw [Category.assoc (φ.left ∣_ R) ψ ((φ.left ⁻¹ᵁ R).ι ≫ φ.left),
              ← Category.assoc ψ ((φ.left ⁻¹ᵁ R).ι) φ.left, hψ,
              Category.assoc (inv emb0) X.embedding.left φ.left]
        _ = (φ.left ∣_ R) ≫ R.ι := by
            rw [hsq_left, hge, ← Category.assoc (inv emb0) emb0 R.ι, IsIso.inv_hom_id,
              Category.id_comp]
        _ = (φ.left ⁻¹ᵁ R).ι ≫ φ.left := morphismRestrict_ι _ _
        _ = 𝟙 _ ≫ ((φ.left ⁻¹ᵁ R).ι ≫ φ.left) := (Category.id_comp _).symm
    · calc emb0φ ≫ ((φ.left ∣_ R) ≫ ψ)
          = emb0 ≫ ψ := by
            rw [← Category.assoc, hemb0φφ]
        _ = emb0φ := by
            refine (cancel_mono (φ.left ⁻¹ᵁ R).ι).mp ?_
            rw [Category.assoc, hψ, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
              hemb0φ]
        _ = emb0φ ≫ 𝟙 _ := (Category.comp_id _).symm
  have hiso : IsIso (φ.left ∣_ R) := ⟨ψ, hφψ, hψφ⟩
  refine ⟨hiso, ?_⟩
  intro x hx
  obtain ⟨t', ht'⟩ : ∃ t', X'.embedding.left t' = φ.left x := hx
  obtain ⟨t, ht⟩ := hg_surj t'
  have hpt : (emb0φ t).1 = X.embedding.left t :=
    congrArg (fun k : Scheme.Hom _ _ => k.base t) hemb0φ
  have hxR : φ.left x ∈ (R : Set X'.X.left) := by
    rw [hRcoe]
    exact ⟨t', ht'⟩
  have h1 : emb0φ t = ⟨x, hxR⟩ := by
    have hinj : Function.Injective (φ.left ∣_ R).base := Scheme.Hom.injective _
    apply hinj
    apply Subtype.ext
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe φ.left R ⟨x, hxR⟩, hpt]
    have h2 : (X.embedding.left ≫ φ.left) t =
        (((Grp.forget (Over 𝐒)).map g).left ≫ X'.embedding.left) t :=
      congrArg (fun k : (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X.left ⟶
        X'.X.left => k.base t) hsq_left
    show (X.embedding.left ≫ φ.left) t = φ.left x
    rw [h2]
    show X'.embedding.left (((Grp.forget (Over 𝐒)).map g).left t) = φ.left x
    rw [ht]
    exact ht'
  exact ⟨t, by
    have h3 := congrArg Subtype.val h1
    rw [hpt] at h3
    exact h3⟩

end HodgeAtoms
