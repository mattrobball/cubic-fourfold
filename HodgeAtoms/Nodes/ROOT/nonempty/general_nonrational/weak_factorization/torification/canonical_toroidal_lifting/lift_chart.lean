module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization
public import Hironaka.Scheme.IdealSheaf.Defs
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.invertible
import HodgeAtoms.Nodes.«def».normalized_blow_up.iso_complement
import HodgeAtoms.Nodes.«def».normalized_blow_up.normal_lift
import HodgeAtoms.Nodes.«def».normalized_blow_up.smooth_base_change
import HodgeAtoms.Nodes.«def».normalized_blow_up.universal_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.principalization_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.resolution_principalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.toric_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.eq_of_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import Hironaka.Scheme.IdealSheaf.Invertible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import Hironaka.Scheme.BlowUp.InvertibleSheaf

/-!
# Toroidal charts of the lift to a normalized blow-up
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj
  TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- If two objects are the base change of `p` along `v`, compatibly with morphisms to `V`, and one
of them is the base change of `z` along `e : V ⟶ X`, then so is the other. -/
private theorem exists_isPullback_of_isPullback {C : Type*} [Category C] {P P' Y V W Z X : C}
    {a : P ⟶ Y} {c : P ⟶ V} {p : Y ⟶ W} {v : V ⟶ W} (h₁ : IsPullback a c p v) {a' : P' ⟶ Y}
    {c' : P' ⟶ V} (h₂ : IsPullback a' c' p v) {l : P' ⟶ Z} {z : Z ⟶ X} {e : V ⟶ X}
    (h₃ : IsPullback l c' z e) : ∃ m : P ⟶ Z, IsPullback m c z e := by
  let ψ := h₁.isoIsPullback _ _ h₂
  have h₄ : IsPullback ψ.hom c c' (𝟙 V) := IsPullback.of_horiz_isIso
    ⟨(h₁.isoIsPullback_hom_snd _ _ h₂).trans (Category.comp_id _).symm⟩
  have h₅ := h₄.paste_horiz h₃
  rw [Category.id_comp] at h₅
  exact ⟨_, h₅⟩

/-- Two morphisms to a normalized blow-up that agree over the base are equal when the source is
integral and the ideal becomes invertible on it. -/
theorem IsNormalizedBlowUp.eq_of_comp_eq {X X' Z : Scheme} [IsIntegral X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [IsIntegral Z] {I : X.IdealSheafData}
    {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) [IsSeparated f] (a b : Z ⟶ X') (h : a ≫ f = b ≫ f)
    (hI : (I.comap (a ≫ f)).IsInvertible) : a = b := by
  have hiso : IsIso (f ∣_ I.support.compl) := hf.isIso_restrict _ fun x hx => hx
  refine eq_of_comp_eq_of_dense f I.support.compl a b h ?_
  refine ((a ≫ f) ⁻¹ᵁ I.support.compl).isOpen.dense ⟨genericPoint Z, ?_⟩
  intro hηV
  have h1 := genericPoint_notMem_support_of_isInvertible hI
  rw [Scheme.IdealSheafData.support_comap] at h1
  exact h1 hηV

/-- The torus of a toric variety consists of smooth points. -/
private theorem ToricVarietyOver.torus_le_smoothLocus (X : ToricVarietyOver 𝐒) (O : X.X.left.Opens)
    (hO : (O : Set X.X.left) = Set.range X.embedding.left) :
    letI : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
    haveI : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
    O ≤ (X.X.left ↘ 𝐒).smoothLocus := by
  let : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
  have : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
  have h1 : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  have h2 : O = X.embedding.left.opensRange := TopologicalSpace.Opens.ext hO
  subst h2
  have h3 : Smooth (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X.hom := smooth_splitTorusOver X.rank
  have h4 : X.embedding.left.opensRange.ι ≫ X.X.hom = X.embedding.left.isoOpensRange.inv ≫
      (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X.hom := by
    rw [← Over.w X.embedding, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  have h5 : Smooth (X.embedding.left.opensRange.ι ≫ X.X.hom) := by
    rw [h4]
    infer_instance
  exact ((X.X.left ↘ 𝐒).smooth_ι_comp_iff_le_smoothLocus _).mp h5

/-- Let `W` be an integral complex variety with an ideal `J`, let `f : Wt ⟶ W` be the normalized
blow-up along `J` and `h` a morphism over `W` from the canonical principalization of `J` on the
functorial resolution of `W` to `Wt`. Suppose that an open subset `V` of `W` has an étale morphism
`ηV` to a toric variety `X` and that `J` is on `V` the pullback of a torus-invariant ideal of `X`
that is the unit ideal on the torus. Then over `V` the morphism `h` is the base change of a toric
morphism along an étale morphism, `f` is the base change along `ηV` of a toric morphism that pulls
the ideal back to an invertible ideal, the composite of the two toric morphisms is proper and an
isomorphism over the torus, and the preimages of the tori are the preimage of the torus of `X`. -/
theorem exists_toric_lift_chart {W : Scheme} [W.Over 𝐒] [IsIntegral W] [IsSeparated (W ↘ 𝐒)]
    [LocallyOfFiniteType (W ↘ 𝐒)] [QuasiCompact (W ↘ 𝐒)] {J : W.IdealSheafData} {Wt : Scheme}
    {f : Wt ⟶ W} (hf : IsNormalizedBlowUp J f)
    (hWn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) (T : Triple ℂ)
    (e : T.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq W).last)
    (he : e.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq W).composite ≫ (W ↘ 𝐒) = T.X.hom)
    (hE : T.E = .empty _)
    (hI : T.I = (J.comap ((Hironaka.Resolution.BRFunctor ℂ).seq W).composite).comap e.hom)
    (h : (Hironaka.Sequence.BP T).last ⟶ Wt)
    (hh : h ≫ f = ((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
      ((Hironaka.Resolution.BRFunctor ℂ).seq W).composite)
    (V : W.Opens) (hV : (V : Set W).Nonempty) (X : ToricVarietyOver 𝐒)
    (ηV : V.toScheme ⟶ X.X.left) [Etale ηV] (hηV : ηV ≫ X.X.hom = V.ι ≫ (W ↘ 𝐒))
    {JX : X.X.left.IdealSheafData}
    (hJX : JX.comap X.action.smul.left =
      JX.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
    (hT : ∀ x ∈ Set.range X.embedding.left, x ∉ JX.support) (hJV : JX.comap ηV = J.comap V.ι) :
    ∃ (Z₁ W₁ : ToricVarietyOver 𝐒) (τ : Z₁.X ⟶ W₁.X) (σ : W₁.X ⟶ X.X)
      (ηVW : (f ⁻¹ᵁ V).toScheme ⟶ W₁.X.left) (ηVZ : (h ⁻¹ᵁ f ⁻¹ᵁ V).toScheme ⟶ Z₁.X.left),
      Etale ηVW ∧ Etale ηVZ ∧ IsToricMorphism (X := Z₁.toComplex) (X' := W₁.toComplex) τ ∧
      ηVW ≫ W₁.X.hom = (f ⁻¹ᵁ V).ι ≫ f ≫ (W ↘ 𝐒) ∧
      ηVZ ≫ Z₁.X.hom = (h ⁻¹ᵁ f ⁻¹ᵁ V).ι ≫ h ≫ f ≫ (W ↘ 𝐒) ∧
      IsPullback ηVZ (h ∣_ f ⁻¹ᵁ V) τ.left ηVW ∧
      IsToricMorphism (X := W₁.toComplex) (X' := X.toComplex) σ ∧
      IsPullback ηVW (f ∣_ V) σ.left ηV ∧ (JX.comap σ.left).IsInvertible ∧
      IsProper (τ ≫ σ).left ∧ (∀ O : X.X.left.Opens,
        (O : Set X.X.left) = Set.range X.embedding.left → IsIso ((τ ≫ σ).left ∣_ O)) ∧
      (∀ z, (τ ≫ σ).left z ∈ Set.range X.embedding.left ↔ z ∈ Set.range Z₁.embedding.left) ∧
      (∀ x, ηVW x ∈ Set.range W₁.embedding.left ↔ ηV ((f ∣_ V) x) ∈ Set.range X.embedding.left) ∧
      ∀ z, ηVZ z ∈ Set.range Z₁.embedding.left ↔
        ηV ((f ∣_ V) ((h ∣_ f ⁻¹ᵁ V) z)) ∈ Set.range X.embedding.left := by
  let : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
  let : V.toScheme.Over 𝐒 := ⟨V.ι ≫ (W ↘ 𝐒)⟩
  have : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
  have : QuasiCompact (X.X.left ↘ 𝐒) := X.quasiCompact
  have : IsSeparated (X.X.left ↘ 𝐒) := X.separated
  have : IsIntegral X.X.left := X.integral
  have hXn : TauCeti.AlgebraicGeometry.IsNormalScheme X.X.left := X.normal
  have : V.ι.IsOver 𝐒 := ⟨rfl⟩
  have : ηV.IsOver 𝐒 := ⟨hηV⟩
  -- the open `V`
  have : CompactSpace W := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (W ↘ 𝐒)
  have : AlgebraicGeometry.IsNoetherian W :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (W ↘ 𝐒) }
  have : Nonempty V.toScheme := hV.to_subtype
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : CompactSpace V.toScheme :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (V : Set W))
  have : LocallyOfFiniteType (V.toScheme ↘ 𝐒) :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ (W ↘ 𝐒)))
  have : QuasiCompact (V.toScheme ↘ 𝐒) := (quasiCompact_iff_compactSpace (V.ι ≫ (W ↘ 𝐒))).2 ‹_›
  have : IsSeparated (V.toScheme ↘ 𝐒) := inferInstanceAs (IsSeparated (V.ι ≫ (W ↘ 𝐒)))
  -- a point of the torus
  let t₀ : X.X.left := X.embedding.left
    ((1 : 𝟙_ (Over 𝐒) ⟶ (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X).left
      (IsLocalRing.closedPoint ℂ))
  have ht₀ : t₀ ∉ JX.support := hT _ ⟨_, rfl⟩
  -- the toric model
  obtain ⟨TX, hTX, hTXo, hTXI, hTXE⟩ := exists_triple_functorialResolution (X := X.X.left) ht₀
  have hEX : IsEmpty TX.E.ι := by
    rw [hTXE]
    exact inferInstanceAs (IsEmpty PEmpty)
  have hXlft : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  have hXqc : QuasiCompact X.X.hom := X.quasiCompact
  have hXsep : IsSeparated X.X.hom := X.separated
  obtain ⟨Wm, fm, hfm⟩ := exists_isNormalizedBlowUp X.X.hom ht₀
  have hfmp : IsProper fm := hfm.isProper X.X.hom
  obtain ⟨hm, hhm⟩ :=
    hfm.exists_lift_principalization ht₀ TX (eqToIso hTX) hTXo.symm hEX hTXI
  obtain ⟨Z₁, W₁, iZ, iW, τ, σ, hτ, hτt, hσ, hσt, hW₁, hWmem, hZmem⟩ :=
    X.exists_toric_lift hJX hT hfm TX hEX (eqToIso hTX) hTXo.symm hTXI hm hhm
  have hσI : (JX.comap σ.left).IsInvertible := by
    have h1 : IsLocallyNoetherian X.X.left := LocallyOfFiniteType.isLocallyNoetherian X.X.hom
    have h2 : IsLocallyNoetherian Wm := LocallyOfFiniteType.isLocallyNoetherian fm
    rw [hσ, Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion _ hfm.isInvertible_comap
  have hρ : (τ ≫ σ).left = iZ.hom ≫ ((Hironaka.Sequence.BP TX).composite ≫ (eqToIso hTX).hom) ≫
      ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).composite := by
    rw [Over.comp_left, hτ, hσ, ← hhm]
    simp only [Category.assoc, iW.inv_hom_id_assoc]
  have hBRp := (functorialResolution_properties (X := X.X.left)).2.1
  have hBPp := (resolution_principalization_properties ht₀ TX (eqToIso hTX) hTXo.symm hEX hTXI).2.1
  -- the triple on `V`
  have hvJ : ∃ v₀ : V.toScheme, v₀ ∉ (JX.comap ηV).support := by
    obtain ⟨t, v, hv⟩ := X.embedding_dense.exists_mem_open ηV.isOpenMap.isOpen_range
      ⟨_, Set.mem_range_self (Classical.arbitrary V.toScheme)⟩
    refine ⟨v, fun h => hT _ (Set.mem_range_self t) ?_⟩
    rw [Scheme.IdealSheafData.support_comap] at h
    rw [← hv]
    exact h
  obtain ⟨v₀, hv₀⟩ := hvJ
  obtain ⟨TV, hTV, hTVo, hTVI, hTVE⟩ := exists_triple_functorialResolution (X := V.toScheme) hv₀
  obtain ⟨LX, hLX⟩ := exists_isPullback_resolution_principalization ηV JX TX TV (eqToIso hTX)
    hTXo.symm hTXE hTXI (eqToIso hTV) hTVo.symm hTVE hTVI
  obtain ⟨LW, hLW⟩ := exists_isPullback_resolution_principalization V.ι J T TV e he hE hI
    (eqToIso hTV) hTVo.symm hTVE (by rw [← hJV]; exact hTVI)
  -- the chart of the normalized blow-up
  obtain ⟨ηVW₀, hηVW₀⟩ : ∃ ηVW₀ : (f ⁻¹ᵁ V).toScheme ⟶ Wm, IsPullback ηVW₀ (f ∣_ V) fm ηV := by
    have hXs : Stacks.AlgebraicGeometry.IsNormal X.X.left :=
      ⟨hXn.isDomain_stalk, hXn.isIntegrallyClosed_stalk⟩
    have hWs : Stacks.AlgebraicGeometry.IsNormal W := ⟨fun _ => inferInstance, hWn⟩
    have hP := hfm.of_isPullback (IsPullback.of_hasPullback fm ηV)
    have hfV := hf.of_isPullback (isPullback_morphismRestrict f V).flip
    rw [← hJV] at hfV
    obtain ⟨φ, hφ⟩ := hfV.exists_iso hP
    have h1 : IsPullback φ.hom (f ∣_ V) (Limits.pullback.snd fm ηV) (𝟙 V.toScheme) :=
      IsPullback.of_horiz_isIso ⟨by rw [hφ, Category.comp_id]⟩
    have h2 := h1.paste_horiz (IsPullback.of_hasPullback fm ηV)
    rw [Category.id_comp] at h2
    exact ⟨_, h2⟩
  -- the chart of the principalization
  obtain ⟨ηVZ₀, hηVZ₀⟩ : ∃ ηVZ₀ : (h ⁻¹ᵁ f ⁻¹ᵁ V).toScheme ⟶ (Hironaka.Sequence.BP TX).last,
      IsPullback ηVZ₀ ((h ∣_ f ⁻¹ᵁ V) ≫ (f ∣_ V)) (hm ≫ fm) ηV := by
    have h1 := (isPullback_morphismRestrict h (f ⁻¹ᵁ V)).flip.paste_vert
      (isPullback_morphismRestrict f V).flip
    rw [← hh] at hLW
    rw [← hhm] at hLX
    exact exists_isPullback_of_isPullback h1 hLW hLX
  have hcomm : ηVZ₀ ≫ hm = (h ∣_ f ⁻¹ᵁ V) ≫ ηVW₀ := by
    have hEW : IsEmpty T.E.ι := by
      rw [hE]
      exact inferInstanceAs (IsEmpty PEmpty)
    have hint : IsIntegral Wt := ((isNormalizedBlowUp_iff J f).mp hf).1
    obtain ⟨x₁, hx₁⟩ := hf.exists_notMem_support
    obtain ⟨g1, -, -, g4, R, hR, -, g5⟩ :=
      resolution_principalization_properties hx₁ T e he hEW hI
    rw [← hh] at g4 g5
    have hηVV : genericPoint W ∈ V :=
      ((genericPoint_spec W).mem_open_set_iff V.isOpen).mpr (by rwa [Set.univ_inter])
    have hne : Nonempty (h ⁻¹ᵁ f ⁻¹ᵁ V).toScheme := by
      refine ⟨⟨((inv ((h ≫ f) ∣_ R)) ⟨_, hR⟩).1, ?_⟩⟩
      have h1 : (inv ((h ≫ f) ∣_ R) ≫ ((h ≫ f) ⁻¹ᵁ R).ι ≫ h ≫ f) ⟨_, hR⟩ = genericPoint W := by
        rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
        rfl
      change (inv ((h ≫ f) ∣_ R) ≫ ((h ≫ f) ⁻¹ᵁ R).ι ≫ h ≫ f) ⟨_, hR⟩ ∈ V
      rw [h1]
      exact hηVV
    have hZV : IsIntegral (h ⁻¹ᵁ f ⁻¹ᵁ V).toScheme :=
      isIntegral_of_isOpenImmersion (h ⁻¹ᵁ f ⁻¹ᵁ V).ι
    have h2 : (ηVZ₀ ≫ hm) ≫ fm = ((h ∣_ f ⁻¹ᵁ V) ≫ (f ∣_ V)) ≫ ηV := by
      rw [Category.assoc, hηVZ₀.w]
    have h3 : ((h ∣_ f ⁻¹ᵁ V) ≫ (f ∣_ V)) ≫ V.ι = (h ⁻¹ᵁ f ⁻¹ᵁ V).ι ≫ h ≫ f := by
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc]
    refine hfm.eq_of_comp_eq _ _ ?_ ?_
    · rw [h2, Category.assoc, Category.assoc, hηVW₀.w]
    · rw [h2, Scheme.IdealSheafData.comap_comp, hJV, ← Scheme.IdealSheafData.comap_comp, h3,
        Scheme.IdealSheafData.comap_comp]
      exact Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion _ g4
  have hsq : IsPullback ηVZ₀ (h ∣_ f ⁻¹ᵁ V) hm ηVW₀ := IsPullback.of_bot hηVZ₀ hcomm hηVW₀
  have hWet : Etale ηVW₀ := MorphismProperty.of_isPullback (P := @Etale) hηVW₀.flip inferInstance
  have hZet : Etale ηVZ₀ := MorphismProperty.of_isPullback (P := @Etale) hsq.flip hWet
  have hτsq : IsPullback iZ.inv hm τ.left iW.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [hτ, iZ.inv_hom_id_assoc]⟩
  have hsq' := hsq.paste_horiz hτsq
  have hσsq : IsPullback iW.inv fm σ.left (𝟙 X.X.left) :=
    IsPullback.of_horiz_isIso ⟨by rw [hσ, iW.inv_hom_id_assoc, Category.comp_id]⟩
  have hsq'' := hηVW₀.paste_horiz hσsq
  rw [Category.comp_id] at hsq''
  have hbase : (ηVW₀ ≫ iW.inv) ≫ W₁.X.hom = (f ⁻¹ᵁ V).ι ≫ f ≫ (W ↘ 𝐒) := by
    rw [← hW₁, Category.assoc, iW.inv_hom_id_assoc, ← Category.assoc, hηVW₀.w, Category.assoc, hηV,
      ← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hWpt : ∀ x, fm (ηVW₀ x) = ηV ((f ∣_ V) x) := fun x =>
    congrArg (fun k : (f ⁻¹ᵁ V).toScheme ⟶ X.X.left => k x) hηVW₀.w
  refine ⟨Z₁, W₁, τ, σ, ηVW₀ ≫ iW.inv, ηVZ₀ ≫ iZ.inv, inferInstance, inferInstance, hτt, hbase, ?_,
    hsq', hσt, hsq'', hσI, ?_, fun O hO => ?_, fun z => ?_, fun x => ?_,
    fun z => ?_⟩
  · rw [← Over.w τ, ← Category.assoc, hsq'.w, Category.assoc, hbase, ← Category.assoc,
      morphismRestrict_ι, Category.assoc]
  · rw [hρ]
    infer_instance
  · rw [hρ, morphismRestrict_comp]
    have h1 := resolution_principalization_isIso_restrict TX (eqToIso hTX) hEX hTXI O
      (X.torus_le_smoothLocus O hO) fun x hx => hT x (hO.le hx)
    have h2 : ∀ U, IsIso (iZ.hom ∣_ U) := fun U => inferInstance
    exact IsIso.comp_isIso' (h2 _) h1
  · rw [← hZmem]
    have h1 : (τ ≫ σ).left = iZ.hom ≫ hm ≫ fm := by
      rw [Over.comp_left, hτ, hσ]
      simp only [Category.assoc, iW.inv_hom_id_assoc]
    exact iff_of_eq (congrArg (fun k : Z₁.X.left ⟶ X.X.left => k z ∈ Set.range X.embedding.left) h1)
  · have h1 : iW.hom ((ηVW₀ ≫ iW.inv) x) = ηVW₀ x := by
      rw [← Scheme.Hom.comp_apply, Category.assoc, iW.inv_hom_id, Category.comp_id]
    rw [← hWmem, h1, hWpt]
  · have h1 : iZ.hom ((ηVZ₀ ≫ iZ.inv) z) = ηVZ₀ z := by
      rw [← Scheme.Hom.comp_apply, Category.assoc, iZ.inv_hom_id, Category.comp_id]
    have h2 : hm (ηVZ₀ z) = ηVW₀ ((h ∣_ f ⁻¹ᵁ V) z) :=
      congrArg (fun k : (h ⁻¹ᵁ f ⁻¹ᵁ V).toScheme ⟶ Wm => k z) hcomm
    rw [← hZmem, h1, h2, hWpt]

end HodgeAtoms
