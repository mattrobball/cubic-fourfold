module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.bridge_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.common_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.normalization_iso_of_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.normalization_toric_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.is_toric_morphism_of_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_restrict_range
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A tightly toroidal birational map between complete toroidal embeddings over `Spec ℂ`
satisfies the complete toroidal birational map predicate `IsToroidalBirationalMap`
(AKMW, TeX 977-998, 1035-1049; conclusion requires complete endpoints). -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge"]
theorem tightlyToroidalCompleteBridge
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom]
    [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (hEmb₁ : IsToroidalEmbedding W₁ U₁) (hEmb₂ : IsToroidalEmbedding W₂ U₂)
    (hProper₁ : IsProper W₁.hom) (hProper₂ : IsProper W₂.hom)
    (ψ : W₁.left.RationalMap W₂.left)
    (hTight : IsTightlyToroidalBirationalMap U₁ U₂ ψ) :
    IsToroidalBirationalMap U₁ U₂ ψ := by
  obtain ⟨i, hover, hψ, Y, hY₁, hY₂, hY₃, hY₄, UY, g₁, g₂, h₁, h₂, hi⟩ :=
    exists_target_of_isTightlyToroidalBirationalMap hTight
  refine ⟨hProper₁, hProper₂, ⟨i, hover, hψ⟩, ?_⟩
  have hg₁ : IsProper g₁.left := h₁.2.2.1
  have hg₂ : IsProper g₂.left := h₂.2.2.1
  -- the common target is complete
  have hdomOf : ∀ {X T : Scheme} [IrreducibleSpace X] [IrreducibleSpace T] (f : X ⟶ T)
      (j : Scheme.PartialIso X T), f.toRationalMap = j.toRationalMap →
      f.toRationalMap.IsDominant ∧ IsDominant f := by
    intro X T _ _ f j hj
    have h1 : f.toRationalMap.IsDominant := by
      rw [hj]
      apply (j.toPartialMap.isDominant_toRationalMap_iff).2
      change IsDominant (j.iso.hom ≫ j.target.ι)
      have h_iso : IsDominant j.iso.hom := by infer_instance
      have h_target : IsDominant j.target.ι := Opens.isDominant_ι j.dense_target
      infer_instance
    have h0 : IsDominant (X.topIso.hom ≫ f) := (f.toPartialMap.isDominant_toRationalMap_iff).1 h1
    exact ⟨h1, IsDominant.of_comp X.topIso.hom f⟩
  have hdom₁ : IsDominant g₁.left := by
    obtain ⟨j, -, hj, -⟩ := h₁.2.2.2
    exact (hdomOf g₁.left j hj).2
  have hsurj : Surjective g₁.left := by
    refine ⟨Set.range_eq_univ.1 ?_⟩
    rw [← g₁.left.isClosedMap.isClosed_range.closure_eq]
    exact g₁.left.denseRange.closure_range
  have hYprop : IsProper Y.hom := by
    have : UniversallyClosed (g₁.left ≫ Y.hom) := by
      rw [Over.w]
      infer_instance
    have : UniversallyClosed Y.hom := UniversallyClosed.of_comp_surjective g₁.left Y.hom
    exact { }
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := {}
  -- over `UY` both morphisms are isomorphisms
  have hloc : ∀ y : Y.left, ∃ q : Y.left, IsClosed ({q} : Set Y.left) ∧
      ∀ V : Y.left.Opens, q ∈ V → y ∈ V := by
    intro y
    obtain ⟨q, hq, hqc⟩ := IsClosed.exists_closed_singleton (isClosed_closure (s := {y}))
      ⟨y, subset_closure rfl⟩
    exact ⟨q, hqc, fun V hV ↦ (specializes_iff_mem_closure.2 hq).mem_open V.isOpen hV⟩
  have hopen : ∀ X : ToricVariety, IsOpenImmersion X.embedding.left :=
    fun X ↦ X.embedding_isOpenImmersion
  have hiso : ∀ y ∈ UY, ∃ N : Y.left.Opens, y ∈ N ∧ N ≤ UY ∧
      IsIso (g₁.left ∣_ N) ∧ IsIso (g₂.left ∣_ N) := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := hloc y
    obtain ⟨V, hqV, X₀, X₁, X₂, t₁, t₂, b₁, b₂, κ, a₁, a₂, -, -, -, -, hs₁, hs₂, sq₁, sq₂,
      htor, -, -⟩ := exists_common_toroidal_chart g₁ g₂ h₁ h₂ q hq
    have := (isIso_toric_restrict_range t₁ b₁.hom hs₁).1
    have := (isIso_toric_restrict_range t₂ b₂.hom hs₂).1
    refine ⟨V.ι ''ᵁ (κ ⁻¹ᵁ X₀.embedding.left.opensRange), ?_, ?_,
      isIso_morphismRestrict_of_isPullback g₁.left V sq₁ _,
      isIso_morphismRestrict_of_isPullback g₂.left V sq₂ _⟩
    · exact ⟨⟨y, hyq V hqV⟩, (htor _).1 hy, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (htor v).2 hv
  have hiso₁ : IsIso (g₁.left ∣_ UY) := isIso_morphismRestrict_of_forall_mem _ _ fun y hy ↦ by
    obtain ⟨N, a, b, c, -⟩ := hiso y hy
    exact ⟨N, a, b, c⟩
  have hiso₂ : IsIso (g₂.left ∣_ UY) := isIso_morphismRestrict_of_forall_mem _ _ fun y hy ↦ by
    obtain ⟨N, a, b, -, c⟩ := hiso y hy
    exact ⟨N, a, b, c⟩
  -- `UY` is not empty
  have hUY : Nonempty UY.toScheme := by
    obtain ⟨y⟩ : Nonempty Y.left := inferInstance
    obtain ⟨q, hq, -⟩ := hloc y
    obtain ⟨V, hqV, X₀, X₁, X₂, t₁, t₂, b₁, b₂, κ, a₁, a₂, hκ, -, -, -, -, -, -, -, htor, -, -⟩ :=
      exists_common_toroidal_chart g₁ g₂ h₁ h₂ q hq
    have hopen : IsOpen (Set.range κ) := κ.isOpenMap.isOpen_range
    obtain ⟨x, hx⟩ := X₀.embedding_dense.exists_mem_open hopen
      ⟨κ ⟨q, hqV⟩, ⟨q, hqV⟩, rfl⟩
    obtain ⟨v, hv⟩ := hx
    exact ⟨⟨v.1, (htor v).2 ⟨x, hv.symm⟩⟩⟩
  -- the common dense open of the two sources
  let j₁ : UY.toScheme ⟶ W₁.left := inv (g₁.left ∣_ UY) ≫ (g₁.left ⁻¹ᵁ UY).ι
  let j₂ : UY.toScheme ⟶ W₂.left := inv (g₂.left ∣_ UY) ≫ (g₂.left ⁻¹ᵁ UY).ι
  have hj₁ : j₁ ≫ g₁.left = UY.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hj₂ : j₂ ≫ g₂.left = UY.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let f₀ : UY.toScheme ⟶ pullback g₁.left g₂.left := pullback.lift j₁ j₂ (hj₁.trans hj₂.symm)
  have hf₁ : f₀ ≫ pullback.fst g₁.left g₂.left = j₁ := pullback.lift_fst _ _ _
  have hf₂ : f₀ ≫ pullback.snd g₁.left g₂.left = j₂ := pullback.lift_snd _ _ _
  have hf₀ : f₀ ≫ pullback.fst g₁.left g₂.left ≫ g₁.left = UY.ι := by
    rw [← Category.assoc, hf₁, hj₁]
  have : TopologicalSpace.NoetherianSpace UY.toScheme :=
    UY.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact f₀ := quasiCompact_of_noetherianSpace_source _
  have : Mono (f₀ ≫ pullback.fst g₁.left g₂.left ≫ g₁.left) := by
    rw [hf₀]
    infer_instance
  have : Mono f₀ := mono_of_mono f₀ (pullback.fst g₁.left g₂.left ≫ g₁.left)
  have : LocallyOfFiniteType (f₀ ≫ pullback.fst g₁.left g₂.left ≫ g₁.left) := by
    rw [hf₀]
    infer_instance
  have : LocallyOfFiniteType f₀ :=
    locallyOfFiniteType_of_comp f₀ (pullback.fst g₁.left g₂.left ≫ g₁.left)
  have : IsIntegral UY.toScheme := isIntegral_of_isOpenImmersion UY.ι
  have hfin : IsFinite f₀.fromNormalization :=
    Stacks.AlgebraicGeometry.isFinite_fromNormalization_of_locallyOfFiniteType f₀
      (Stacks.AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType_over_field ℂ
        (pullback.fst g₁.left g₂.left ≫ W₁.hom))
  -- the refinement
  let Z : Over 𝐒 := Over.mk (f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left ≫ W₁.hom)
  have hZint : IsIntegral Z.left := inferInstanceAs (IsIntegral f₀.normalization)
  have hZprop : IsProper Z.hom :=
    inferInstanceAs (IsProper (f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left ≫ W₁.hom))
  let z₁ : Z ⟶ W₁ := Over.homMk (f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left)
    (Category.assoc _ _ _)
  have hz₂w : (f₀.fromNormalization ≫ pullback.snd g₁.left g₂.left) ≫ W₂.hom = Z.hom := by
    have e : pullback.snd g₁.left g₂.left ≫ W₂.hom = pullback.fst g₁.left g₂.left ≫ W₁.hom := by
      rw [← Over.w g₁, ← Over.w g₂, pullback.condition_assoc]
    exact (Category.assoc _ _ _).trans (congrArg _ e)
  let z₂ : Z ⟶ W₂ := Over.homMk (f₀.fromNormalization ≫ pullback.snd g₁.left g₂.left) hz₂w
  let pZ : Z.left ⟶ Y.left :=
    f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left ≫ g₁.left
  have hpZw : pZ ≫ Y.hom = Z.hom := by
    change (f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left ≫ g₁.left) ≫ Y.hom = _
    simp only [Category.assoc, Over.w]
    rfl
  have hpZ₁ : z₁.left ≫ g₁.left = pZ := Category.assoc _ _ _
  have hpZ₂ : z₂.left ≫ g₂.left = pZ :=
    (Category.assoc _ _ _).trans (congrArg _ pullback.condition.symm)
  have hz₁ : IsProper z₁.left :=
    inferInstanceAs (IsProper (f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left))
  have hz₂ : IsProper z₂.left :=
    inferInstanceAs (IsProper (f₀.fromNormalization ≫ pullback.snd g₁.left g₂.left))
  have hpZprop : IsProper pZ := by
    rw [← hpZ₁]
    infer_instance
  let UZ : Z.left.Opens := pZ ⁻¹ᵁ UY
  -- the refinement maps birationally to both sources
  have hbir : ∀ (W : Over 𝐒) [IsIntegral W.left] (g : W ⟶ Y) [IsIso (g.left ∣_ UY)] (z : Z ⟶ W)
      [IsProper z.left] (j : UY.toScheme ⟶ W.left), j = inv (g.left ∣_ UY) ≫ (g.left ⁻¹ᵁ UY).ι →
      f₀.toNormalization ≫ z.left = j →
      ∃ k : Scheme.PartialIso Z.left W.left,
        k.IsOver Z.hom W.hom ∧ z.left.toRationalMap = k.toRationalMap := by
    intro W _ g _ z _ j hj hz
    let T := g.left ⁻¹ᵁ UY
    have h1 : (g.left ∣_ UY) ≫ j = T.ι := by
      rw [hj, IsIso.hom_inv_id_assoc]
    have hr : Set.range ((g.left ∣_ UY) ≫ f₀.toNormalization) ⊆
        Set.range (z.left ⁻¹ᵁ T).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (((g.left ∣_ UY) ≫ f₀.toNormalization) ≫ z.left) x ∈ T
      rw [Category.assoc, hz, h1]
      exact x.2
    let l := IsOpenImmersion.lift (z.left ⁻¹ᵁ T).ι _ hr
    have hl : l ≫ (z.left ⁻¹ᵁ T).ι = (g.left ∣_ UY) ≫ f₀.toNormalization :=
      IsOpenImmersion.lift_fac _ _ _
    have hlz : l ≫ z.left ∣_ T = 𝟙 _ := by
      rw [← cancel_mono T.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hl,
        Category.assoc, hz, h1, Category.id_comp]
    have hldom : IsDominant l := by
      have : IsDominant ((g.left ∣_ UY) ≫ f₀.toNormalization) := by infer_instance
      refine ⟨?_⟩
      have hd := (this.denseRange).preimage (z.left ⁻¹ᵁ T).ι.isOpenEmbedding.isOpenMap
      refine hd.mono ?_
      rintro x ⟨u, hu⟩
      refine ⟨u, (z.left ⁻¹ᵁ T).ι.isOpenEmbedding.injective ?_⟩
      rw [← hu, ← hl]
      rfl
    have : IsIso (l ≫ z.left ∣_ T) := by
      rw [hlz]
      infer_instance
    have : IsIso (z.left ∣_ T) := isIso_of_dominant_section l (z.left ∣_ T)
    have hTne : (T : Set W.left).Nonempty := by
      obtain ⟨u⟩ := hUY
      have := (inv (g.left ∣_ UY)) u
      exact ⟨this.1, this.2⟩
    have hT'ne : ((z.left ⁻¹ᵁ T : Z.left.Opens) : Set Z.left).Nonempty := by
      obtain ⟨u⟩ := hUY
      have := (inv (g.left ∣_ UY) ≫ l) u
      exact ⟨this.1, this.2⟩
    exact exists_partialIso_of_isIso_restrict z T (T.isOpen.dense hTne)
      ((z.left ⁻¹ᵁ T).isOpen.dense hT'ne)
  have := hz₁
  have := hz₂
  have hk₁ := hbir W₁ g₁ z₁ j₁ rfl (by
    change f₀.toNormalization ≫ f₀.fromNormalization ≫ pullback.fst g₁.left g₂.left = j₁
    rw [f₀.toNormalization_fromNormalization_assoc, hf₁])
  have hk₂ := hbir W₂ g₂ z₂ j₂ rfl (by
    change f₀.toNormalization ≫ f₀.fromNormalization ≫ pullback.snd g₁.left g₂.left = j₂
    rw [f₀.toNormalization_fromNormalization_assoc, hf₂])
  -- local toric charts of the refinement
  have hchart : ∀ p : Z.left, IsClosed ({p} : Set Z.left) →
      (∃ (N : W₁.left.Opens) (_ : z₁.left p ∈ N) (Xq : ToricVariety)
        (a : N.toScheme ⟶ Xq.X.left) (X : ToricVariety) (s : X.X ⟶ Xq.X)
        (eta : (z₁.left ⁻¹ᵁ N).toScheme ⟶ X.X.left),
        Etale a ∧ a ≫ Xq.X.hom = N.ι ≫ W₁.hom ∧
        (∀ w : N.toScheme, w.1 ∈ U₁ ↔ a w ∈ Set.range Xq.embedding.left) ∧
        IsToricMorphism s ∧ Etale eta ∧ eta ≫ X.X.hom = (z₁.left ⁻¹ᵁ N).ι ≫ Z.hom ∧
        (∀ x : (z₁.left ⁻¹ᵁ N).toScheme, x.1 ∈ UZ ↔ eta x ∈ Set.range X.embedding.left) ∧
        IsPullback eta (z₁.left ∣_ N) s.left a) ∧
      (∃ (N : W₂.left.Opens) (_ : z₂.left p ∈ N) (Xq : ToricVariety)
        (a : N.toScheme ⟶ Xq.X.left) (X : ToricVariety) (s : X.X ⟶ Xq.X)
        (eta : (z₂.left ⁻¹ᵁ N).toScheme ⟶ X.X.left),
        Etale a ∧ a ≫ Xq.X.hom = N.ι ≫ W₂.hom ∧
        (∀ w : N.toScheme, w.1 ∈ U₂ ↔ a w ∈ Set.range Xq.embedding.left) ∧
        IsToricMorphism s ∧ Etale eta ∧ eta ≫ X.X.hom = (z₂.left ⁻¹ᵁ N).ι ≫ Z.hom ∧
        (∀ x : (z₂.left ⁻¹ᵁ N).toScheme, x.1 ∈ UZ ↔ eta x ∈ Set.range X.embedding.left) ∧
        IsPullback eta (z₂.left ∣_ N) s.left a) := by
    intro p hp
    have hy : IsClosed ({pZ p} : Set Y.left) := by
      have := pZ.isClosedMap _ hp
      rwa [Set.image_singleton] at this
    obtain ⟨V, hyV, X₀, X₁, X₂, t₁, t₂, b₁, b₂, κ, a₁, a₂, hκ, hκw, ha₁, ha₂, hs₁, hs₂, sq₁, sq₂,
      htor, hU₁, hU₂⟩ := exists_common_toroidal_chart g₁ g₂ h₁ h₂ (pZ p) hy
    have heq : ∀ {X : ToricVariety} (t : X.X ⟶ X₀.X)
        (b : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ≅
          TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank))
        (_ : X.embedding ≫ t = (Grp.forget (Over 𝐒)).map b.hom ≫ X₀.embedding),
        ((Grp.forget (Over 𝐒)).map b.hom ⊗ₘ t) ≫ X₀.action.smul = X.action.smul ≫ t := by
      intro X t b h
      obtain ⟨g, hg, he⟩ := isToricMorphism_of_embedding t b.hom h
      have : Mono X₀.embedding.left := inferInstance
      have : Mono X₀.embedding := Over.mono_of_mono_left _
      have e : (Grp.forget (Over 𝐒)).map g = (Grp.forget (Over 𝐒)).map b.hom :=
        (cancel_mono X₀.embedding).1 (hg.symm.trans h)
      rw [e] at he
      exact he
    obtain ⟨X, s₁, s₂, eta, ht₁, ht₂, het, hover', htor', sqz₁, hz, sqz₂⟩ :=
      exists_toric_chart_of_normalization g₁ g₂ UY f₀ hf₀ V X₀ X₁ X₂ t₁ t₂ b₁ b₂ κ hκw a₁ a₂
        hs₁ hs₂ (heq t₁ b₁ hs₁) (heq t₂ b₂ hs₂) sq₁ sq₂ htor
    have hover₀ : eta ≫ X.X.hom = (f₀.fromNormalization ⁻¹ᵁ
        ((pullback.fst g₁.left g₂.left ≫ g₁.left) ⁻¹ᵁ V)).ι ≫ Z.hom := by
      refine hover'.trans (congrArg _ ?_)
      rw [← hpZw]
      simp only [pZ, Category.assoc]
    -- a side of the chart
    have hside : ∀ {W : Over 𝐒} (g : W ⟶ Y) (U : W.left.Opens) (Xq : ToricVariety)
        (t : Xq.X ⟶ X₀.X)
        (b : TauCeti.SplitTorus.groupScheme ℂ (Fin Xq.rank) ≅
          TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank))
        (_ : Xq.embedding ≫ t = (Grp.forget (Over 𝐒)).map b.hom ≫ X₀.embedding)
        (a : (g.left ⁻¹ᵁ V).toScheme ⟶ Xq.X.left) (_ : IsPullback a (g.left ∣_ V) t.left κ)
        (_ : ∀ w : (g.left ⁻¹ᵁ V).toScheme, w.1 ∈ U ↔ g.left w.1 ∈ UY),
        Etale a ∧ ∀ w : (g.left ⁻¹ᵁ V).toScheme,
          w.1 ∈ U ↔ a w ∈ Set.range Xq.embedding.left := by
      intro W g U Xq t b h a sq hU
      refine ⟨MorphismProperty.of_isPullback (P := @Etale) sq.flip hκ, fun w ↦ ?_⟩
      have e : κ ((g.left ∣_ V) w) = t.left (a w) := by
        change ((g.left ∣_ V) ≫ κ) w = (a ≫ t.left) w
        rw [sq.w]
      have e' : ((g.left ∣_ V) w).1 = g.left w.1 := by
        change ((g.left ∣_ V) ≫ V.ι) w = ((g.left ⁻¹ᵁ V).ι ≫ g.left) w
        rw [morphismRestrict_ι]
      rw [hU, ← e', htor, e]
      constructor
      · exact (isIso_toric_restrict_range t b.hom h).2 _
      · rintro ⟨u, hu⟩
        refine ⟨((Grp.forget (Over 𝐒)).map b.hom).left u, ?_⟩
        rw [← hu]
        change (((Grp.forget (Over 𝐒)).map b.hom).left ≫ X₀.embedding.left) u =
          (Xq.embedding.left ≫ t.left) u
        exact congrArg (fun m : _ ⟶ X₀.X ↦ m.left u) h.symm
    obtain ⟨hae₁, hat₁⟩ := hside g₁ U₁ X₁ t₁ b₁ hs₁ a₁ sq₁ hU₁
    obtain ⟨hae₂, hat₂⟩ := hside g₂ U₂ X₂ t₂ b₂ hs₂ a₂ sq₂ hU₂
    refine ⟨?_, ?_⟩
    · have hN : z₁.left p ∈ g₁.left ⁻¹ᵁ V := by
        change (z₁.left ≫ g₁.left) p ∈ V
        rw [hpZ₁]
        exact hyV
      exact ⟨g₁.left ⁻¹ᵁ V, hN, X₁, a₁, X, s₁, eta, hae₁, ha₁, hat₁, ht₁, het, hover₀,
        fun x ↦ (htor' x).symm, sqz₁⟩
    · have hN : z₂.left p ∈ g₂.left ⁻¹ᵁ V := by
        change (z₂.left ≫ g₂.left) p ∈ V
        rw [hpZ₂]
        exact hyV
      refine ⟨g₂.left ⁻¹ᵁ V, hN, X₂, a₂, X, s₂, (Scheme.isoOfEq _ hz).hom ≫ eta, hae₂, ha₂,
        hat₂, ht₂, ?_, ?_, fun x ↦ ?_, sqz₂⟩
      · have := het
        infer_instance
      · rw [Category.assoc, hover₀]
        exact Scheme.isoOfEq_hom_ι_assoc _ hz _
      · have e : ((Scheme.isoOfEq _ hz).hom x).1 = x.1 := by
          change ((Scheme.isoOfEq _ hz).hom ≫ Scheme.Opens.ι _) x = x.1
          rw [Scheme.isoOfEq_hom_ι]
          rfl
        have := htor' ((Scheme.isoOfEq _ hz).hom x)
        rw [e] at this
        exact this.symm
  have hT₁ : IsToroidalMorphism UZ U₁ z₁ :=
    isToroidalMorphism_of_charts UZ U₁ z₁ hEmb₁ hz₁ hk₁ fun p hp ↦ (hchart p hp).1
  have hT₂ : IsToroidalMorphism UZ U₂ z₂ :=
    isToroidalMorphism_of_charts UZ U₂ z₂ hEmb₂ hz₂ hk₂ fun p hp ↦ (hchart p hp).2
  refine ⟨Z, hZint, inferInstance, inferInstance, inferInstance, hZprop, UZ, z₁, z₂, hT₁, hT₂, ?_⟩
  -- the two maps of the refinement are compatible with `ψ`
  subst hψ
  obtain ⟨k, -, hk⟩ := hk₁
  obtain ⟨hdomr, hdomz⟩ := hdomOf z₁.left k hk
  refine toRationalMap_comp_eq_of_restrict z₁.left i.toPartialMap z₂.left ?_
  change (z₁.left ⁻¹ᵁ i.source).ι ≫ z₂.left =
    z₁.left ∣_ i.source ≫ i.iso.hom ≫ i.target.ι
  set D : Z.left.Opens := z₁.left ⁻¹ᵁ i.source with hD
  have hg : (D.ι ≫ z₂.left) ≫ g₂.left = (z₁.left ∣_ i.source ≫ i.iso.hom ≫ i.target.ι) ≫
      g₂.left := by
    have e : (D.ι ≫ z₂.left) ≫ g₂.left = D.ι ≫ pZ :=
      (Category.assoc _ _ _).trans (congrArg _ hpZ₂)
    have e' : (z₁.left ∣_ i.source ≫ i.iso.hom ≫ i.target.ι) ≫ g₂.left = D.ι ≫ pZ := by
      simp only [Category.assoc]
      rw [hi, ← Category.assoc, morphismRestrict_ι, Category.assoc, hpZ₁]
    exact e.trans e'.symm
  obtain ⟨u⟩ := hUY
  have hne : ((i.source ⊓ g₁.left ⁻¹ᵁ UY : W₁.left.Opens) : Set W₁.left).Nonempty := by
    have h1 : ((g₁.left ⁻¹ᵁ UY : W₁.left.Opens) : Set W₁.left).Nonempty :=
      ⟨_, ((inv (g₁.left ∣_ UY)) u).2⟩
    exact nonempty_preirreducible_inter i.source.isOpen (g₁.left ⁻¹ᵁ UY).isOpen
      i.dense_source.nonempty h1
  obtain ⟨x, hx⟩ := z₁.left.denseRange.exists_mem_open
    (i.source ⊓ g₁.left ⁻¹ᵁ UY).isOpen hne
  have hxD : x ∈ D := hx.1
  have : Nonempty D.toScheme := ⟨⟨x, hxD⟩⟩
  have : IsIntegral D.toScheme := isIntegral_of_isOpenImmersion D.ι
  let M : D.toScheme.Opens := (D.ι ≫ pZ) ⁻¹ᵁ UY
  have hxM : (⟨x, hxD⟩ : D.toScheme) ∈ M := by
    change pZ x ∈ UY
    rw [← hpZ₁]
    exact hx.2
  have hM : IsDominant M.ι := Opens.isDominant_ι (M.isOpen.dense ⟨_, hxM⟩)
  refine ext_of_isDominant_of_isSeparated W₂.hom ?_ M.ι ?_
  · rw [← Over.w g₂]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) hg).trans
      (Category.assoc _ _ _))
  · refine eq_of_comp_eq_of_isIso_restrict g₂.left UY _ _
      ((Category.assoc _ _ _).trans ((congrArg _ hg).trans (Category.assoc _ _ _).symm))
      fun y ↦ ?_
    have e : (M.ι ≫ D.ι ≫ z₂.left) ≫ g₂.left = M.ι ≫ D.ι ≫ pZ := by
      rw [Category.assoc, Category.assoc, hpZ₂]
    rw [e]
    exact y.2
end HodgeAtoms
