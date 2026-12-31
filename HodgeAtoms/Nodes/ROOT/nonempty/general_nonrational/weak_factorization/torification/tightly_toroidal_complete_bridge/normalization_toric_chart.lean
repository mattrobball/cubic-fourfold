module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.normalization_chart_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_restrict_range

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

universe u

/-- The toric chart of the normalization of the fibre product of two morphisms in the open set
over which both are isomorphisms, over a common toric chart of the two morphisms. -/
theorem exists_toric_chart_of_normalization
    {Y W₁ W₂ : Over 𝐒} (g₁ : W₁ ⟶ Y) (g₂ : W₂ ⟶ Y) (UY : Y.left.Opens)
    (f₀ : UY.toScheme ⟶ pullback g₁.left g₂.left) [QuasiCompact f₀] [QuasiSeparated f₀]
    (hf₀ : f₀ ≫ pullback.fst g₁.left g₂.left ≫ g₁.left = UY.ι)
    (V : Y.left.Opens) (X₀ X₁ X₂ : ToricVariety)
    (t₁ : X₁.X ⟶ X₀.X) (t₂ : X₂.X ⟶ X₀.X)
    (b₁ : TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank) ≅
      TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank))
    (b₂ : TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank) ≅
      TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank))
    (κ : V.toScheme ⟶ X₀.X.left) [Etale κ] (hκ : κ ≫ X₀.X.hom = V.ι ≫ Y.hom)
    (a₁ : (g₁.left ⁻¹ᵁ V).toScheme ⟶ X₁.X.left)
    (a₂ : (g₂.left ⁻¹ᵁ V).toScheme ⟶ X₂.X.left)
    (hsq₁ : X₁.embedding ≫ t₁ = (Grp.forget (Over 𝐒)).map b₁.hom ≫ X₀.embedding)
    (hsq₂ : X₂.embedding ≫ t₂ = (Grp.forget (Over 𝐒)).map b₂.hom ≫ X₀.embedding)
    (heq₁ : ((Grp.forget (Over 𝐒)).map b₁.hom ⊗ₘ t₁) ≫ X₀.action.smul =
      X₁.action.smul ≫ t₁)
    (heq₂ : ((Grp.forget (Over 𝐒)).map b₂.hom ⊗ₘ t₂) ≫ X₀.action.smul =
      X₂.action.smul ≫ t₂)
    (sq₁ : IsPullback a₁ (g₁.left ∣_ V) t₁.left κ)
    (sq₂ : IsPullback a₂ (g₂.left ∣_ V) t₂.left κ)
    (htor : ∀ v : V.toScheme, v.1 ∈ UY ↔ κ v ∈ Set.range X₀.embedding.left) :
    ∃ (X : ToricVariety) (s₁ : X.X ⟶ X₁.X) (s₂ : X.X ⟶ X₂.X)
      (eta : (f₀.fromNormalization ⁻¹ᵁ
        ((pullback.fst g₁.left g₂.left ≫ g₁.left) ⁻¹ᵁ V)).toScheme ⟶ X.X.left),
      IsToricMorphism s₁ ∧ IsToricMorphism s₂ ∧ Etale eta ∧
      eta ≫ X.X.hom = (f₀.fromNormalization ⁻¹ᵁ
        ((pullback.fst g₁.left g₂.left ≫ g₁.left) ⁻¹ᵁ V)).ι ≫ f₀.fromNormalization ≫
          pullback.fst g₁.left g₂.left ≫ g₁.left ≫ Y.hom ∧
      (∀ x, eta x ∈ Set.range X.embedding.left ↔
        (f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left ≫ g₁.left) x.1 ∈ UY) ∧
      IsPullback eta ((f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left) ∣_
        (g₁.left ⁻¹ᵁ V)) s₁.left a₁ ∧
      ∃ h : (f₀.fromNormalization ≫ pullback.snd g₁.left g₂.left) ⁻¹ᵁ (g₂.left ⁻¹ᵁ V) =
          f₀.fromNormalization ⁻¹ᵁ ((pullback.fst g₁.left g₂.left ≫ g₁.left) ⁻¹ᵁ V),
        IsPullback ((Scheme.isoOfEq _ h).hom ≫ eta)
          ((f₀.fromNormalization ≫ pullback.snd g₁.left g₂.left) ∣_ (g₂.left ⁻¹ᵁ V))
          s₂.left a₂ := by
  let pr₁ := pullback.fst g₁.left g₂.left
  let pr₂ := pullback.snd g₁.left g₂.left
  let P : (pullback g₁.left g₂.left).Opens := (pr₁ ≫ g₁.left) ⁻¹ᵁ V
  have hP₂ : pr₂ ⁻¹ᵁ (g₂.left ⁻¹ᵁ V) = P := by
    change (pr₂ ≫ g₂.left) ⁻¹ᵁ V = (pr₁ ≫ g₁.left) ⁻¹ᵁ V
    rw [pullback.condition]
  let p₁ : P.toScheme ⟶ (g₁.left ⁻¹ᵁ V).toScheme := pr₁ ∣_ (g₁.left ⁻¹ᵁ V)
  let p₂ : P.toScheme ⟶ (g₂.left ⁻¹ᵁ V).toScheme :=
    (Scheme.isoOfEq _ hP₂).inv ≫ pr₂ ∣_ (g₂.left ⁻¹ᵁ V)
  have hp₁ : p₁ ≫ (g₁.left ⁻¹ᵁ V).ι = P.ι ≫ pr₁ := morphismRestrict_ι _ _
  have hp₂ : p₂ ≫ (g₂.left ⁻¹ᵁ V).ι = P.ι ≫ pr₂ := by
    simp only [p₂, Category.assoc, morphismRestrict_ι]
    rw [← Category.assoc, Scheme.isoOfEq_inv_ι]
  have hg₁ : (g₁.left ∣_ V) ≫ V.ι = (g₁.left ⁻¹ᵁ V).ι ≫ g₁.left := morphismRestrict_ι _ _
  have hg₂ : (g₂.left ∣_ V) ≫ V.ι = (g₂.left ⁻¹ᵁ V).ι ≫ g₂.left := morphismRestrict_ι _ _
  have hp : (p₁ ≫ g₁.left ∣_ V) ≫ V.ι = P.ι ≫ pr₁ ≫ g₁.left := by
    rw [Category.assoc, hg₁, ← Category.assoc, hp₁, Category.assoc]
  have sqP : IsPullback p₁ p₂ (g₁.left ∣_ V) (g₂.left ∣_ V) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · rw [← cancel_mono V.ι, hp, Category.assoc p₂, hg₂, reassoc_of% hp₂, pullback.condition]
    · intro T φ φ' h h'
      rw [← cancel_mono P.ι]
      apply pullback.hom_ext
      · have := congrArg (· ≫ (g₁.left ⁻¹ᵁ V).ι) h
        simpa only [Category.assoc, hp₁] using this
      · have := congrArg (· ≫ (g₂.left ⁻¹ᵁ V).ι) h'
        simpa only [Category.assoc, hp₂] using this
    · intro T x y hxy
      have hc : (x ≫ (g₁.left ⁻¹ᵁ V).ι) ≫ g₁.left = (y ≫ (g₂.left ⁻¹ᵁ V).ι) ≫ g₂.left := by
        rw [Category.assoc, Category.assoc, ← hg₁, ← hg₂, ← Category.assoc, hxy, Category.assoc]
      let z := pullback.lift _ _ hc
      have hz : Set.range z ⊆ Set.range P.ι := by
        rintro _ ⟨s, rfl⟩
        rw [Scheme.Opens.range_ι]
        change (z ≫ pr₁ ≫ g₁.left) s ∈ V
        have : z ≫ pr₁ ≫ g₁.left = (x ≫ g₁.left ∣_ V) ≫ V.ι := by
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, hg₁]
        rw [this]
        exact ((x ≫ g₁.left ∣_ V) s).2
      let l := IsOpenImmersion.lift P.ι z hz
      have hl : l ≫ P.ι = z := IsOpenImmersion.lift_fac _ _ _
      refine ⟨l, ?_, ?_⟩
      · rw [← cancel_mono (g₁.left ⁻¹ᵁ V).ι, Category.assoc, hp₁, ← Category.assoc, hl]
        exact pullback.lift_fst _ _ _
      · rw [← cancel_mono (g₂.left ⁻¹ᵁ V).ι, Category.assoc, hp₂, ← Category.assoc, hl]
        exact pullback.lift_snd _ _ _
  have ht : pullback.fst t₁.left t₂.left ≫ t₁.left = pullback.snd t₁.left t₂.left ≫ t₂.left :=
    pullback.condition
  have hρ : (p₁ ≫ a₁) ≫ t₁.left = (p₂ ≫ a₂) ≫ t₂.left := by
    rw [Category.assoc, sq₁.w, Category.assoc, sq₂.w, ← Category.assoc, sqP.w, Category.assoc]
  let ρ : P.toScheme ⟶ pullback t₁.left t₂.left := pullback.lift _ _ hρ
  have hsqρ : IsPullback ρ (p₁ ≫ g₁.left ∣_ V) (pullback.fst t₁.left t₂.left ≫ t₁.left) κ :=
    isPullback_lift_of_isPullback sq₁ sq₂ sqP ρ (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  have : Etale ρ := MorphismProperty.of_isPullback (P := @Etale) hsqρ.flip inferInstance
  -- the diagonal torus
  have hd : ∀ (Xi : ToricVariety) (t : Xi.X ⟶ X₀.X)
      (b : TauCeti.SplitTorus.groupScheme ℂ (Fin Xi.rank) ≅
        TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)),
      Xi.embedding ≫ t = (Grp.forget (Over 𝐒)).map b.hom ≫ X₀.embedding →
      ((Grp.forget (Over 𝐒)).map b.inv ≫ Xi.embedding).left ≫ t.left = X₀.embedding.left := by
    intro Xi t b h
    have : ((Grp.forget (Over 𝐒)).map b.inv ≫ Xi.embedding) ≫ t = X₀.embedding :=
      (Category.assoc _ _ _).trans ((congrArg _ h).trans
        ((Iso.inv_comp_eq ((Grp.forget (Over 𝐒)).mapIso b)).2 rfl))
    exact congrArg CommaMorphism.left this
  let f : (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X.left ⟶
      pullback t₁.left t₂.left := pullback.lift (f := t₁.left) (g := t₂.left)
    (((Grp.forget (Over 𝐒)).map b₁.inv ≫ X₁.embedding).left)
    (((Grp.forget (Over 𝐒)).map b₂.inv ≫ X₂.embedding).left)
    ((hd X₁ t₁ b₁ hsq₁).trans (hd X₂ t₂ b₂ hsq₂).symm)
  have hf₁ : f ≫ pullback.fst t₁.left t₂.left =
      ((Grp.forget (Over 𝐒)).map b₁.inv ≫ X₁.embedding).left := pullback.lift_fst _ _ _
  have hf₂ : f ≫ pullback.snd t₁.left t₂.left =
      ((Grp.forget (Over 𝐒)).map b₂.inv ≫ X₂.embedding).left := pullback.lift_snd _ _ _
  have hf : f ≫ pullback.fst t₁.left t₂.left ≫ t₁.left = X₀.embedding.left := by
    rw [← Category.assoc, hf₁]
    exact hd X₁ t₁ b₁ hsq₁
  have : IsOpenImmersion X₀.embedding.left := X₀.embedding_isOpenImmersion
  have : IsSeparated X₀.X.hom := X₀.separated
  have : LocallyOfFiniteType X₀.X.hom := X₀.locallyOfFiniteType
  have : QuasiCompact X₀.X.hom := X₀.quasiCompact
  have : IsSeparated X₁.X.hom := X₁.separated
  have : IsSeparated X₂.X.hom := X₂.separated
  have : IsSeparated t₁.left := by
    have : IsSeparated (t₁.left ≫ X₀.X.hom) := by rw [Over.w]; infer_instance
    exact IsSeparated.of_comp t₁.left X₀.X.hom
  have : IsSeparated t₂.left := by
    have : IsSeparated (t₂.left ≫ X₀.X.hom) := by rw [Over.w]; infer_instance
    exact IsSeparated.of_comp t₂.left X₀.X.hom
  have : IsLocallyNoetherian X₀.X.left := LocallyOfFiniteType.isLocallyNoetherian X₀.X.hom
  have : CompactSpace X₀.X.left := QuasiCompact.compactSpace_of_compactSpace X₀.X.hom
  have : IsNoetherian X₀.X.left := {}
  have : TopologicalSpace.NoetherianSpace
      (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X.left :=
    X₀.embedding.left.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact X₀.embedding.left := quasiCompact_of_noetherianSpace_source _
  have : IsSeparated X₀.embedding.left := IsSeparated.isSeparated_of_mono _
  have : QuasiCompact (f ≫ pullback.fst t₁.left t₂.left ≫ t₁.left) := by
    rw [hf]
    infer_instance
  have : QuasiCompact f := QuasiCompact.of_comp f (pullback.fst t₁.left t₂.left ≫ t₁.left)
  have : QuasiSeparated (f ≫ pullback.fst t₁.left t₂.left ≫ t₁.left) := by
    rw [hf]
    infer_instance
  have : QuasiSeparated f :=
    QuasiSeparated.of_comp f (pullback.fst t₁.left t₂.left ≫ t₁.left)
  -- the torus part
  let q : (f₀ ⁻¹ᵁ P).toScheme ⟶ V.toScheme := (f₀ ∣_ P) ≫ p₁ ≫ g₁.left ∣_ V
  have hq : q ≫ V.ι = (f₀ ⁻¹ᵁ P).ι ≫ UY.ι := by
    simp only [q, Category.assoc]
    rw [hg₁, reassoc_of% hp₁, ← Category.assoc (f₀ ∣_ P), morphismRestrict_ι, Category.assoc, hf₀]
  have : IsOpenImmersion (q ≫ V.ι) := by
    rw [hq]
    infer_instance
  have : IsOpenImmersion q := IsOpenImmersion.of_comp q V.ι
  have hrange : Set.range q = κ ⁻¹' Set.range X₀.embedding.left := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      refine (htor _).1 ?_
      change (q ≫ V.ι) x ∈ UY
      rw [hq]
      exact x.1.2
    · intro hv
      have hv' : v.1 ∈ UY := (htor v).2 hv
      let o : UY.toScheme := ⟨v.1, hv'⟩
      have ho : f₀ o ∈ P := by
        change (f₀ ≫ pr₁ ≫ g₁.left) o ∈ V
        rw [hf₀]
        exact v.2
      refine ⟨⟨o, ho⟩, V.ι.isOpenEmbedding.injective ?_⟩
      change (q ≫ V.ι) ⟨o, ho⟩ = v.1
      rw [hq]
      rfl
  have hκrange : Set.range (q ≫ κ) ⊆ Set.range X₀.embedding.left := by
    rintro _ ⟨x, rfl⟩
    exact (Set.ext_iff.1 hrange (q x)).1 ⟨x, rfl⟩
  let κT := IsOpenImmersion.lift X₀.embedding.left (q ≫ κ) hκrange
  have hκT : κT ≫ X₀.embedding.left = q ≫ κ := IsOpenImmersion.lift_fac _ _ _
  have outer : IsPullback κT q X₀.embedding.left κ := by
    refine IsOpenImmersion.isPullback κT q X₀.embedding.left κ hκT.symm ?_
    exact TopologicalSpace.Opens.ext hrange.symm
  have htE : ∀ (Xi : ToricVariety) (t : Xi.X ⟶ X₀.X)
      (b : TauCeti.SplitTorus.groupScheme ℂ (Fin Xi.rank) ≅
        TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)),
      Xi.embedding ≫ t = (Grp.forget (Over 𝐒)).map b.hom ≫ X₀.embedding →
      IsIso (t.left ∣_ X₀.embedding.left.opensRange) :=
    fun Xi t b h ↦ (isIso_toric_restrict_range t b.hom h).1
  have := htE X₁ t₁ b₁ hsq₁
  have := htE X₂ t₂ b₂ hsq₂
  have hcomm : κT ≫ f = (f₀ ∣_ P) ≫ ρ := by
    have key : (κT ≫ f) ≫ pullback.fst t₁.left t₂.left ≫ t₁.left = q ≫ κ :=
      (Category.assoc _ _ _).trans ((congrArg (κT ≫ ·) hf).trans hκT)
    have key' : ((f₀ ∣_ P) ≫ ρ) ≫ pullback.fst t₁.left t₂.left ≫ t₁.left = q ≫ κ := by
      rw [Category.assoc, hsqρ.w]
      simp only [q, Category.assoc]
    have hmem : ∀ x, (q ≫ κ) x ∈ X₀.embedding.left.opensRange :=
      fun x ↦ hκrange ⟨x, rfl⟩
    apply pullback.hom_ext
    · refine eq_of_comp_eq_of_isIso_restrict t₁.left X₀.embedding.left.opensRange _ _ ?_ ?_
      · simpa only [Category.assoc] using key.trans key'.symm
      · intro x
        have e : ((κT ≫ f) ≫ pullback.fst t₁.left t₂.left) ≫ t₁.left = q ≫ κ := by
          simpa only [Category.assoc] using key
        rw [e]
        exact hmem x
    · refine eq_of_comp_eq_of_isIso_restrict t₂.left X₀.embedding.left.opensRange _ _ ?_ ?_
      · rw [ht] at key key'
        simpa only [Category.assoc] using key.trans key'.symm
      · intro x
        have e : ((κT ≫ f) ≫ pullback.snd t₁.left t₂.left) ≫ t₂.left = q ≫ κ := by
          rw [ht] at key
          simpa only [Category.assoc] using key
        rw [e]
        exact hmem x
  have inner : IsPullback κT (f₀ ∣_ P) f ρ := by
    refine IsPullback.of_bot (h₃₁ := κ) (v₂₁ := p₁ ≫ g₁.left ∣_ V)
      (v₂₂ := pullback.fst t₁.left t₂.left ≫ t₁.left) ?_ hcomm hsqρ
    rw [hf]
    exact outer
  obtain ⟨m, hm⟩ := exists_isPullback_fromNormalization_restrict f₀ P f ρ κT inner
  obtain ⟨X, β, e, s₁, s₂, hs₁, hs₂, hemb, ht₁, ht₂, -⟩ :=
    exists_toric_refinement t₁ t₂ b₁ b₂ hsq₁ hsq₂ heq₁ heq₂ hf₁ hf₂
  let eta : (f₀.fromNormalization ⁻¹ᵁ P).toScheme ⟶ X.X.left := m ≫ e.inv
  let π : (f₀.fromNormalization ⁻¹ᵁ P).toScheme ⟶ V.toScheme :=
    (f₀.fromNormalization ∣_ P) ≫ p₁ ≫ g₁.left ∣_ V
  have h1 : IsPullback eta (f₀.fromNormalization ∣_ P) (e.hom ≫ f.fromNormalization) ρ := by
    have h0 : IsPullback e.inv (𝟙 _) e.hom (𝟙 f.normalization) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h2 : IsPullback e.inv f.fromNormalization (e.hom ≫ f.fromNormalization) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h3 := hm.paste_horiz h2
    rwa [Category.comp_id] at h3
  let σ : X.X ⟶ X₀.X := s₁ ≫ t₁
  have hσ₁ : σ.left = (e.hom ≫ f.fromNormalization) ≫
      pullback.fst t₁.left t₂.left ≫ t₁.left := by
    simp only [σ, Over.comp_left, hs₁, Category.assoc]
  have hσ₂ : s₂ ≫ t₂ = σ := by
    apply Over.OverMorphism.ext
    rw [hσ₁, Over.comp_left, hs₂, ht]
    simp only [Category.assoc]
  have big : IsPullback eta π σ.left κ := by
    rw [hσ₁]
    exact h1.paste_vert hsqρ
  have hπ : π ≫ V.ι = (f₀.fromNormalization ⁻¹ᵁ P).ι ≫ f₀.fromNormalization ≫
      pr₁ ≫ g₁.left := by
    simp only [π, Category.assoc]
    rw [hg₁, reassoc_of% hp₁, ← Category.assoc (f₀.fromNormalization ∣_ P), morphismRestrict_ι,
      Category.assoc]
  have hσemb : X.embedding ≫ σ = (Grp.forget (Over 𝐒)).map β.hom ≫ X₀.embedding := by
    apply Over.OverMorphism.ext
    change X.embedding.left ≫ σ.left =
      ((Grp.forget (Over 𝐒)).map β.hom).left ≫ X₀.embedding.left
    rw [hσ₁]
    simp only [Category.assoc]
    rw [reassoc_of% hemb]
    exact (Category.assoc _ _ _).trans (congrArg _
      ((f.toNormalization_fromNormalization_assoc _).trans hf))
  have htorus : ∀ x, eta x ∈ Set.range X.embedding.left ↔
      (f₀.fromNormalization ≫ pr₁ ≫ g₁.left) x.1 ∈ UY := by
    intro x
    have h2 : σ.left (eta x) = κ (π x) := by
      change (eta ≫ σ.left) x = (π ≫ κ) x
      rw [big.w]
    have h3 : (π x).1 = (f₀.fromNormalization ≫ pr₁ ≫ g₁.left) x.1 := by
      change (π ≫ V.ι) x = ((f₀.fromNormalization ⁻¹ᵁ P).ι ≫ f₀.fromNormalization ≫
        pr₁ ≫ g₁.left) x
      rw [hπ]
    rw [← h3, htor, ← h2]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨((Grp.forget (Over 𝐒)).map β.hom).left y, ?_⟩
      rw [← hy]
      change (((Grp.forget (Over 𝐒)).map β.hom).left ≫ X₀.embedding.left) y =
        (X.embedding.left ≫ σ.left) y
      exact (congrArg (fun m : _ ⟶ X₀.X ↦ m.left y) hσemb).symm
    · exact (isIso_toric_restrict_range σ β.hom hσemb).2 (eta x)
  have hη₁ : eta ≫ s₁.left = ((f₀.fromNormalization ∣_ P) ≫ p₁) ≫ a₁ := by
    rw [hs₁, ← Category.assoc e.hom, ← Category.assoc, h1.w, Category.assoc, Category.assoc]
    exact congrArg _ (pullback.lift_fst _ _ _)
  have hη₂ : eta ≫ s₂.left = ((f₀.fromNormalization ∣_ P) ≫ p₂) ≫ a₂ := by
    rw [hs₂, ← Category.assoc e.hom, ← Category.assoc, h1.w, Category.assoc, Category.assoc]
    exact congrArg _ (pullback.lift_snd _ _ _)
  have hz₁ : (f₀.fromNormalization ≫ pr₁) ∣_ (g₁.left ⁻¹ᵁ V) =
      (f₀.fromNormalization ∣_ P) ≫ p₁ := morphismRestrict_comp _ _ _
  have h₂ : (f₀.fromNormalization ≫ pr₂) ⁻¹ᵁ (g₂.left ⁻¹ᵁ V) =
      f₀.fromNormalization ⁻¹ᵁ P :=
    congrArg (fun U ↦ f₀.fromNormalization ⁻¹ᵁ U) hP₂
  have sqz₁ : IsPullback eta ((f₀.fromNormalization ≫ pr₁) ∣_ (g₁.left ⁻¹ᵁ V)) s₁.left a₁ := by
    refine IsPullback.of_bot (h₃₁ := κ) (v₂₁ := g₁.left ∣_ V) (v₂₂ := t₁.left) ?_ ?_ sq₁
    · have e1 : (f₀.fromNormalization ≫ pr₁) ∣_ (g₁.left ⁻¹ᵁ V) ≫ g₁.left ∣_ V = π :=
        (congrArg (· ≫ g₁.left ∣_ V) hz₁).trans (Category.assoc _ _ _)
      exact (congrArg (fun m ↦ IsPullback eta m σ.left κ) e1).mpr big
    · rw [hz₁]
      exact hη₁
  have sqz₂ : IsPullback ((Scheme.isoOfEq _ h₂).hom ≫ eta)
      ((f₀.fromNormalization ≫ pr₂) ∣_ (g₂.left ⁻¹ᵁ V)) s₂.left a₂ := by
    have hι : (Scheme.isoOfEq _ h₂).hom ≫ (f₀.fromNormalization ⁻¹ᵁ P).ι =
        ((f₀.fromNormalization ≫ pr₂) ⁻¹ᵁ (g₂.left ⁻¹ᵁ V)).ι := Scheme.isoOfEq_hom_ι _ _
    have hr : (f₀.fromNormalization ≫ pr₂) ∣_ (g₂.left ⁻¹ᵁ V) ≫ (g₂.left ⁻¹ᵁ V).ι =
        ((f₀.fromNormalization ≫ pr₂) ⁻¹ᵁ (g₂.left ⁻¹ᵁ V)).ι ≫ f₀.fromNormalization ≫ pr₂ :=
      morphismRestrict_ι _ _
    have hzp : (f₀.fromNormalization ≫ pr₂) ∣_ (g₂.left ⁻¹ᵁ V) =
        (Scheme.isoOfEq _ h₂).hom ≫ (f₀.fromNormalization ∣_ P) ≫ p₂ := by
      rw [← cancel_mono (g₂.left ⁻¹ᵁ V).ι, hr]
      simp only [Category.assoc]
      rw [hp₂, ← Category.assoc (f₀.fromNormalization ∣_ P), morphismRestrict_ι,
        Category.assoc, reassoc_of% hι]
    have hzg : (f₀.fromNormalization ≫ pr₂) ∣_ (g₂.left ⁻¹ᵁ V) ≫ g₂.left ∣_ V =
        (Scheme.isoOfEq _ h₂).hom ≫ π := by
      rw [← cancel_mono V.ι, Category.assoc, hg₂, reassoc_of% hr, Category.assoc, hπ,
        reassoc_of% hι]
      have hc : pr₂ ≫ g₂.left = pr₁ ≫ g₁.left := pullback.condition.symm
      rw [hc]
    refine IsPullback.of_bot (h₃₁ := κ) (v₂₁ := g₂.left ∣_ V) (v₂₂ := t₂.left) ?_ ?_ sq₂
    · have h0 : IsPullback (Scheme.isoOfEq _ h₂).hom
          ((f₀.fromNormalization ≫ pr₂) ∣_ (g₂.left ⁻¹ᵁ V) ≫ g₂.left ∣_ V) π (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [hzg, Category.comp_id]⟩
      have h0' := h0.paste_horiz big
      rw [Category.id_comp] at h0'
      rw [← Over.comp_left, hσ₂]
      exact h0'
    · rw [Category.assoc, hη₂, hzp]
      simp only [Category.assoc]
  have : Etale eta := MorphismProperty.of_isPullback (P := @Etale) big.flip inferInstance
  have hover : eta ≫ X.X.hom = (f₀.fromNormalization ⁻¹ᵁ P).ι ≫ f₀.fromNormalization ≫
      pr₁ ≫ g₁.left ≫ Y.hom := by
    rw [← Over.w σ, reassoc_of% big.w, hκ, reassoc_of% hπ]
  exact ⟨X, s₁, s₂, eta, ht₁, ht₂, this, hover, htorus, sqz₁, h₂, sqz₂⟩

end HodgeAtoms
