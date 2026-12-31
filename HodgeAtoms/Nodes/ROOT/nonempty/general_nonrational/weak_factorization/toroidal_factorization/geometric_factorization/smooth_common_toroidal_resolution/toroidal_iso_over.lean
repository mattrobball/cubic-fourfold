module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision_private.helpers_0
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A toroidal morphism of complete varieties whose source open is the preimage of the target
open is an isomorphism over the target open. -/
@[blueprint "toroidal_morphism_isIso_restrict"]
theorem toroidalMorphism_isIso_restrict
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens) (f : W₁ ⟶ W₂)
    (hf : IsToroidalMorphism U₁ U₂ f) (hU : U₁ = f.left ⁻¹ᵁ U₂) :
    IsIso (f.left ∣_ U₂) := by
  have key : ∀ q : W₂.left, IsClosed ({q} : Set W₂.left) →
      ∃ V₂ : W₂.left.Opens, q ∈ V₂ ∧ ∀ O : W₂.left.Opens, O ≤ V₂ → O ≤ U₂ →
        IsIso (f.left ∣_ O) := by
    intro q hq
    have : IsProper f.left := hf.2.2.1
    obtain ⟨i, hi_over, hi_rat, hcharts⟩ := hf.2.2.2
    obtain ⟨p, hp, hpq⟩ := ChartLocalSubdivision.exists_closedPoint_fiber f hf q hq
    obtain ⟨c_q, c_p, τ, fr, hVeq, hsq, hτ, -, hpb⟩ := hcharts q hq p hp hpq
    obtain ⟨g, hg_emb, -⟩ := hτ
    refine ⟨c_q.chart.V, c_q.chart.p_mem_V, fun O hOV hOU => ?_⟩
    have : Nonempty c_p.chart.V.toScheme := ⟨⟨p, c_p.chart.p_mem_V⟩⟩
    have : Nonempty c_q.chart.V.toScheme := ⟨⟨q, c_q.chart.p_mem_V⟩⟩
    have : IsIntegral c_p.chart.V.toScheme := isIntegral_of_isOpenImmersion c_p.chart.V.ι
    have : IsIntegral c_q.chart.V.toScheme := isIntegral_of_isOpenImmersion c_q.chart.V.ι
    have : Etale c_p.chart.eta := c_p.chart.eta_etale
    have : Etale c_q.chart.eta := c_q.chart.eta_etale
    -- `f` is birational, so `fr` is an isomorphism at the generic point.
    have hξ : f.left (genericPoint W₁.left) = genericPoint W₂.left := by
      have : JacobsonSpace W₂.left := LocallyOfFiniteType.jacobsonSpace W₂.hom
      have hclosed : IsClosed (Set.range f.left) := by
        rw [← Set.image_univ]
        exact f.left.isClosedMap _ isClosed_univ
      have huniv : Set.range f.left = Set.univ := by
        by_contra hne
        obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
          (Set.nonempty_compl.mpr hne) hclosed.isOpen_compl.isLocallyClosed
        obtain ⟨x, -, hx⟩ := ChartLocalSubdivision.exists_closedPoint_fiber f hf y hyc
        exact hy ⟨x, hx⟩
      have h1 := (genericPoint_spec W₁.left).image f.left.continuous
      rw [Set.image_univ, huniv, closure_univ] at h1
      exact h1.eq (genericPoint_spec W₂.left)
    have hbir : i.iso.hom ≫ i.target.ι = i.source.ι ≫ f.left := by
      have : i.toPartialMap.IsOver W₁.hom W₂.hom := ⟨(Category.assoc _ _ _).trans hi_over⟩
      exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
        W₁.hom W₂.hom (Over.w f)).mp (Scheme.PartialMap.equiv.symm (Quotient.eq.mp hi_rat))
    have hst_oi : ∀ {A B : Scheme} (h : A ⟶ B) [IsOpenImmersion h] (a : A),
        IsIso (h.stalkMap a) := fun h _ a =>
      ((IsOpenImmersion.iff_isIso_stalkMap (f := h)).mp inferInstance).2 a
    have hst : IsIso (f.left.stalkMap (genericPoint W₁.left)) := by
      obtain ⟨x₀, hx₀⟩ := i.dense_source.nonempty
      have hmem : genericPoint W₁.left ∈ i.source :=
        (genericPoint_specializes x₀).mem_open i.source.isOpen hx₀
      have h1 := Scheme.Hom.stalkMap_comp i.source.ι f.left ⟨genericPoint W₁.left, hmem⟩
      have hcomp : IsIso ((i.source.ι ≫ f.left).stalkMap ⟨genericPoint W₁.left, hmem⟩) := by
        rw [← hbir]
        exact hst_oi (i.iso.hom ≫ i.target.ι) _
      have : IsIso (i.source.ι.stalkMap ⟨genericPoint W₁.left, hmem⟩) := hst_oi i.source.ι _
      have : IsIso (f.left.stalkMap (i.source.ι ⟨genericPoint W₁.left, hmem⟩) ≫
          i.source.ι.stalkMap ⟨genericPoint W₁.left, hmem⟩) := by
        rw [← h1]; exact hcomp
      exact IsIso.of_isIso_comp_right
        (f.left.stalkMap (i.source.ι ⟨genericPoint W₁.left, hmem⟩))
        (i.source.ι.stalkMap ⟨genericPoint W₁.left, hmem⟩)
    have hξ₁ : c_p.chart.V.ι (genericPoint c_p.chart.V.toScheme) = genericPoint W₁.left :=
      genericPoint_eq_of_isOpenImmersion c_p.chart.V.ι
    have hξ₂ : c_q.chart.V.ι (genericPoint c_q.chart.V.toScheme) = genericPoint W₂.left :=
      genericPoint_eq_of_isOpenImmersion c_q.chart.V.ι
    have hfr_gen : fr (genericPoint c_p.chart.V.toScheme) =
        genericPoint c_q.chart.V.toScheme := by
      apply c_q.chart.V.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply, hξ₁, hξ, hξ₂]
    have hfr_iso : IsIso (fr.stalkMap (genericPoint c_p.chart.V.toScheme)) := by
      have h1 := Scheme.Hom.stalkMap_comp c_p.chart.V.ι f.left (genericPoint c_p.chart.V.toScheme)
      have h2 := Scheme.Hom.stalkMap_comp fr c_q.chart.V.ι (genericPoint c_p.chart.V.toScheme)
      have hst_fV : IsIso (f.left.stalkMap (c_p.chart.V.ι (genericPoint c_p.chart.V.toScheme))) := by
        rw [hξ₁]; exact hst
      have hst_Vι : IsIso (c_p.chart.V.ι.stalkMap (genericPoint c_p.chart.V.toScheme)) :=
        hst_oi c_p.chart.V.ι _
      have : IsIso (c_q.chart.V.ι.stalkMap (fr (genericPoint c_p.chart.V.toScheme))) :=
        hst_oi c_q.chart.V.ι _
      have hst_comp : IsIso ((c_p.chart.V.ι ≫ f.left).stalkMap
          (genericPoint c_p.chart.V.toScheme)) := by
        rw [h1]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hst_fV hst_Vι
      have hst_comp2 : IsIso ((fr ≫ c_q.chart.V.ι).stalkMap
          (genericPoint c_p.chart.V.toScheme)) := by
        rw [← hsq]; exact hst_comp
      have : IsIso (c_q.chart.V.ι.stalkMap (fr (genericPoint c_p.chart.V.toScheme)) ≫
          fr.stalkMap (genericPoint c_p.chart.V.toScheme)) := by
        rw [← h2]; exact hst_comp2
      exact IsIso.of_isIso_comp_left
        (c_q.chart.V.ι.stalkMap (fr (genericPoint c_p.chart.V.toScheme)))
        (fr.stalkMap (genericPoint c_p.chart.V.toScheme))
    have hg : IsIso g :=
      ChartLocalSubdivision.isIso_splitTorus_of_birational_pullback τ hg_emb fr
        c_p.chart.eta c_q.chart.eta hpb hfr_gen hfr_iso
    -- The torus embeddings, and the isomorphism of tori.
    let E₁ : (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.rank)).X.left ⟶
        c_p.chart.X.X.left := c_p.chart.X.toComplex.embedding.left
    let E₂ : (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.rank)).X.left ⟶
        c_q.chart.X.X.left := c_q.chart.X.toComplex.embedding.left
    have : IsOpenImmersion E₁ := c_p.chart.X.toComplex.embedding_isOpenImmersion
    have : IsOpenImmersion E₂ := c_q.chart.X.toComplex.embedding_isOpenImmersion
    let e : (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.rank)).X.left ≅
        (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.rank)).X.left :=
      (Over.forget 𝐒).mapIso ((Grp.forget (Over 𝐒)).mapIso (@asIso _ _ _ _ g hg))
    have hE : E₁ ≫ τ.left = e.hom ≫ E₂ := congrArg CommaMorphism.left hg_emb
    have hT₁ : ∀ x : c_p.chart.V.toScheme,
        c_p.chart.V.ι x ∈ U₁ ↔ c_p.chart.eta x ∈ Set.range E₁ := by
      intro x
      rw [show Set.range E₁ = Set.range c_p.chart.X.embedding.left from
        c_p.chart.X.range_toComplex_embedding]
      exact c_p.torus_preimage x
    have hT₂ : ∀ x : c_q.chart.V.toScheme,
        c_q.chart.V.ι x ∈ U₂ ↔ c_q.chart.eta x ∈ Set.range E₂ := by
      intro x
      rw [show Set.range E₂ = Set.range c_q.chart.X.embedding.left from
        c_q.chart.X.range_toComplex_embedding]
      exact c_q.torus_preimage x
    let j := W₂.left.homOfLE hOV
    have hj : j ≫ c_q.chart.V.ι = O.ι := W₂.left.homOfLE_ι hOV
    have hrb : Set.range (j ≫ c_q.chart.eta) ⊆ Set.range E₂ := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Hom.comp_apply]
      refine (hT₂ (j y)).1 ?_
      rw [← Scheme.Hom.comp_apply, hj]
      exact hOU y.2
    let b := IsOpenImmersion.lift E₂ (j ≫ c_q.chart.eta) hrb
    have hb : b ≫ E₂ = j ≫ c_q.chart.eta := IsOpenImmersion.lift_fac _ _ _
    have hw : (b ≫ e.inv ≫ E₁) ≫ τ.left = j ≫ c_q.chart.eta := by
      rw [Category.assoc, Category.assoc, hE, e.inv_hom_id_assoc, hb]
    let s := hpb.lift (b ≫ e.inv ≫ E₁) j hw
    have hs₁ : s ≫ c_p.chart.eta = b ≫ e.inv ≫ E₁ := hpb.lift_fst _ _ _
    have hs₂ : s ≫ fr = j := hpb.lift_snd _ _ _
    have hsf : (s ≫ c_p.chart.V.ι) ≫ f.left = O.ι := by
      rw [Category.assoc, hsq, ← Category.assoc, hs₂, hj]
    have hBV : f.left ⁻¹ᵁ O ≤ c_p.chart.V := by
      intro y hy
      change y ∈ (c_p.chart.V : Set W₁.left)
      rw [hVeq]
      exact hOV hy
    have hrs : Set.range (s ≫ c_p.chart.V.ι) ⊆ Set.range (f.left ⁻¹ᵁ O).ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      change f.left ((s ≫ c_p.chart.V.ι) y) ∈ O
      rw [← Scheme.Hom.comp_apply, hsf]
      exact y.2
    let s' := IsOpenImmersion.lift (f.left ⁻¹ᵁ O).ι (s ≫ c_p.chart.V.ι) hrs
    have hs' : s' ≫ (f.left ⁻¹ᵁ O).ι = s ≫ c_p.chart.V.ι := IsOpenImmersion.lift_fac _ _ _
    refine ⟨s', ?_, ?_⟩
    · rw [← cancel_mono (f.left ⁻¹ᵁ O).ι, Category.assoc, hs', Category.id_comp]
      let k := W₁.left.homOfLE hBV
      have hk : k ≫ c_p.chart.V.ι = (f.left ⁻¹ᵁ O).ι := W₁.left.homOfLE_ι hBV
      have hkfr : (f.left ∣_ O) ≫ j = k ≫ fr := by
        rw [← cancel_mono c_q.chart.V.ι, Category.assoc, Category.assoc, hj, ← hsq,
          ← Category.assoc k, hk, morphismRestrict_ι]
      have hra : Set.range (k ≫ c_p.chart.eta) ⊆ Set.range E₁ := by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Hom.comp_apply]
        refine (hT₁ (k y)).1 ?_
        rw [← Scheme.Hom.comp_apply, hk, hU]
        exact hOU y.2
      let a := IsOpenImmersion.lift E₁ (k ≫ c_p.chart.eta) hra
      have ha : a ≫ E₁ = k ≫ c_p.chart.eta := IsOpenImmersion.lift_fac _ _ _
      have hag : a ≫ e.hom = (f.left ∣_ O) ≫ b := by
        apply (cancel_mono E₂).1
        rw [Category.assoc, Category.assoc, hb, ← hE, ← Category.assoc a,
          ha, Category.assoc, hpb.w, ← Category.assoc, ← hkfr, Category.assoc]
      have hsk : (f.left ∣_ O) ≫ s = k := by
        refine hpb.hom_ext ?_ ?_
        · rw [Category.assoc, hs₁, ← Category.assoc, ← hag, Category.assoc,
            e.hom_inv_id_assoc, ha]
        · rw [Category.assoc, hs₂, hkfr]
      rw [← Category.assoc, hsk, hk]
    · rw [← cancel_mono O.ι, Category.assoc, Category.id_comp, morphismRestrict_ι,
        ← Category.assoc, hs', hsf]
  have : JacobsonSpace W₂.left := LocallyOfFiniteType.jacobsonSpace W₂.hom
  choose V hmem hV using fun q : closedPoints W₂.left => key q.1 q.2
  have hcov : ⨆ q, V q = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hx
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (Z := ((⨆ q, V q : W₂.left.Opens) : Set W₂.left)ᶜ) ⟨x, hx⟩
      (⨆ q, V q).isOpen.isClosed_compl.isLocallyClosed
    exact hy (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hyc⟩, hmem ⟨y, hyc⟩⟩)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (f := f.left ∣_ U₂) (fun q => U₂.ι ⁻¹ᵁ V q) ?_ (fun q => ?_)
  · rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
  · have h1 : U₂.ι ''ᵁ (U₂.ι ⁻¹ᵁ V q) ≤ V q := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    have h2 : U₂.ι ''ᵁ (U₂.ι ⁻¹ᵁ V q) ≤ U₂ := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict f.left U₂ (U₂.ι ⁻¹ᵁ V q))).2 (hV q _ h1 h2)

end HodgeAtoms
