module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.resolution_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_morphism_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Composing a toroidal morphism with the functorial resolution of its source gives a toroidal
morphism, for the preimage of the source open. -/
@[blueprint "toroidal_morphism_resolution_comp"]
theorem IsToroidalMorphism.resolution_comp
    {Z₀ Z W : Over 𝐒}
    [IsIntegral Z₀.left] [IsSeparated Z₀.hom] [LocallyOfFiniteType Z₀.hom] [QuasiCompact Z₀.hom]
    [IsIntegral Z.left] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    {U₀ : Z₀.left.Opens} {U : W.left.Opens} {f : Z₀ ⟶ W} (hf : IsToroidalMorphism U₀ U f)
    (r : Z ⟶ Z₀)
    (hr : letI : Z₀.left.Over 𝐒 := ⟨Z₀.hom⟩
      have : LocallyOfFiniteType (Z₀.left ↘ 𝐒) := inferInstanceAs (LocallyOfFiniteType Z₀.hom)
      have : QuasiCompact (Z₀.left ↘ 𝐒) := inferInstanceAs (QuasiCompact Z₀.hom)
      have : IsSeparated (Z₀.left ↘ 𝐒) := inferInstanceAs (IsSeparated Z₀.hom)
      ∃ i : Z.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).last,
        r.left = i.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).composite) :
    IsToroidalMorphism (r.left ⁻¹ᵁ U₀) U (r ≫ f) := by
  have hr' := hr
  let : Z₀.left.Over 𝐒 := ⟨Z₀.hom⟩
  obtain ⟨i, hi⟩ := hr'
  have : LocallyOfFiniteType (Z₀.left ↘ 𝐒) := inferInstanceAs (LocallyOfFiniteType Z₀.hom)
  have : QuasiCompact (Z₀.left ↘ 𝐒) := inferInstanceAs (QuasiCompact Z₀.hom)
  have : IsSeparated (Z₀.left ↘ 𝐒) := inferInstanceAs (IsSeparated Z₀.hom)
  have : CompactSpace Z₀.left :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace Z₀.hom
  have : AlgebraicGeometry.IsNoetherian Z₀.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian Z₀.hom }
  have hproj : IsGrothendieckProjective ((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).composite :=
    Scheme.BlowUpSequence.isProjective_composite _
  have hprop : IsProper ((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).composite := inferInstance
  have hrproper : IsProper r.left := by rw [hi]; infer_instance
  -- `r` is an isomorphism over the smooth locus of `Z₀`
  have hZ₀re : Z₀.left.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral _
  set T := (Z₀.left ↘ 𝐒).smoothLocus
  have hiso : IsIso (((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).composite ∣_ T) :=
    Hironaka.Resolution.BR_isIso_over_smoothLocus_of_class Z₀.left hZ₀re
  have hrT : IsIso (r.left ∣_ T) := by
    rw [hi, morphismRestrict_comp]
    have h1 : IsIso (i.hom ∣_
        ((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).composite ⁻¹ᵁ T) :=
      MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme)
        (isPullback_morphismRestrict i.hom _).flip
        (MorphismProperty.isomorphisms.infer_property i.hom)
    exact IsIso.comp_isIso' h1 hiso
  have hη : genericPoint Z₀.left ∈ T := (Z₀.left ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
  have hTd : Dense (T : Set Z₀.left) := T.isOpen.dense ⟨_, hη⟩
  have hTne : Nonempty (r.left ⁻¹ᵁ T).toScheme := by
    exact ⟨(inv (r.left ∣_ T)) ⟨_, hη⟩⟩
  have hTd' : Dense ((r.left ⁻¹ᵁ T : Z.left.Opens) : Set Z.left) := by
    obtain ⟨x⟩ := hTne
    exact (r.left ⁻¹ᵁ T).isOpen.dense ⟨_, x.2⟩
  have hsurj : Function.Surjective r.left := by
    have hclosed : IsClosed (Set.range r.left) := by
      rw [← Set.image_univ]
      exact r.left.isClosedMap _ isClosed_univ
    have hsub : (T : Set Z₀.left) ⊆ Set.range r.left := by
      intro y hy
      refine ⟨((inv (r.left ∣_ T)) ⟨y, hy⟩).1, ?_⟩
      have h : ((inv (r.left ∣_ T)) ≫ (r.left ∣_ T) ≫ T.ι) ⟨y, hy⟩ = y := by
        rw [IsIso.inv_hom_id_assoc]
        rfl
      rwa [morphismRestrict_ι] at h
    intro y
    have huniv : Set.range r.left = Set.univ := by
      rw [← hclosed.closure_eq, (hTd.mono hsub).closure_eq]
    change y ∈ Set.range r.left
    rw [huniv]
    trivial
  have : IsDominant r.left := ⟨hsurj.denseRange⟩
  -- birationality
  let j : Scheme.PartialIso Z.left Z₀.left :=
    { source := r.left ⁻¹ᵁ T
      dense_source := hTd'
      target := T
      dense_target := hTd
      iso := asIso (r.left ∣_ T) }
  have hjfac : j.iso.hom ≫ j.target.ι = j.source.ι ≫ r.left := morphismRestrict_ι r.left T
  have hj_over : j.IsOver Z.hom Z₀.hom := by
    change j.iso.hom ≫ j.target.ι ≫ Z₀.hom = j.source.ι ≫ Z.hom
    rw [← Category.assoc, hjfac, Category.assoc, Over.w r]
  have hj : j.toRationalMap = r.left.toRationalMap := by
    have : j.toPartialMap.IsOver Z.hom Z₀.hom :=
      ⟨(Category.assoc _ _ _).trans hj_over⟩
    exact Quotient.sound ((Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
      Z.hom Z₀.hom (Over.w r)).mpr hjfac)
  obtain ⟨i₁, hi₁over, hi₁rat, hcharts⟩ := hf.2.2.2
  have hfproper : IsProper f.left := hf.2.2.1
  -- charts of the composite
  have hchart : ∀ q : W.left, IsClosed ({q} : Set W.left) →
      ∀ p' : Z.left, IsClosed ({p'} : Set Z.left) → (r ≫ f).left p' = q →
        ∃ c_q : ToroidalChartAtPoint W U q,
          ∃ c_p : ToroidalChartAtPoint Z (r.left ⁻¹ᵁ U₀) p',
            ∃ τ : c_p.chart.X.X ⟶ c_q.chart.X.X,
              ∃ f_restrict : c_p.chart.V.toScheme ⟶ c_q.chart.V.toScheme,
                (c_p.chart.V : Set Z.left) =
                    (r ≫ f).left.base ⁻¹' (c_q.chart.V : Set W.left) ∧
                  c_p.chart.V.ι ≫ (r ≫ f).left = f_restrict ≫ c_q.chart.V.ι ∧
                    IsToricMorphism (X := c_p.chart.X.toComplex)
                      (X' := c_q.chart.X.toComplex) τ ∧
                      c_p.chart.eta ≫ τ.left = f_restrict ≫ c_q.chart.eta ∧
                        IsPullback c_p.chart.eta f_restrict τ.left c_q.chart.eta := by
    intro q hq p' hp' hpq
    have hpclosed : IsClosed ({r.left p'} : Set Z₀.left) := by
      have h := r.left.isClosedMap {p'} hp'
      rwa [Set.image_singleton] at h
    obtain ⟨c_q, c_p, τ, fr, hVeq, hsq, hτ, -, hpb⟩ :=
      hcharts q hq (r.left p') hpclosed hpq
    obtain ⟨c', ρ, rV, hV', hρ, hpbρ, hsqρ⟩ :=
      c_p.exists_resolution U₀ r hr p' rfl
    have hpb' : IsPullback c'.chart.eta (rV ≫ fr) (ρ ≫ τ).left c_q.chart.eta :=
      hpbρ.paste_vert hpb
    refine ⟨c_q, c', ρ ≫ τ, rV ≫ fr, ?_, ?_, IsToricMorphism.comp hρ hτ, hpb'.w, hpb'⟩
    · have h1 : (c'.chart.V : Set Z.left) = r.left ⁻¹' (c_p.chart.V : Set Z₀.left) := by
        rw [hV']
        rfl
      rw [h1, hVeq]
      rfl
    · change c'.chart.V.ι ≫ r.left ≫ f.left = _
      rw [← Category.assoc, hsqρ, Category.assoc, hsq, Category.assoc]
  have hembZ : IsToroidalEmbedding Z (r.left ⁻¹ᵁ U₀) := by
    intro p' hp'
    have hpclosed : IsClosed ({r.left p'} : Set Z₀.left) := by
      have h := r.left.isClosedMap {p'} hp'
      rwa [Set.image_singleton] at h
    obtain ⟨c_p⟩ := hf.1 (r.left p') hpclosed
    obtain ⟨c', -⟩ := c_p.exists_resolution U₀ r hr p' rfl
    exact ⟨c'⟩
  refine ⟨hembZ, hf.2.1, ?_, j.trans i₁, hj_over.trans hi₁over, ?_, hchart⟩
  · change IsProper (r.left ≫ f.left)
    infer_instance
  · rw [partialIso_trans_toRationalMap j i₁ r.left.toRationalMap hj, ← hi₁rat,
      Scheme.RationalMap.comp_toRationalMap]
    rfl

end HodgeAtoms
