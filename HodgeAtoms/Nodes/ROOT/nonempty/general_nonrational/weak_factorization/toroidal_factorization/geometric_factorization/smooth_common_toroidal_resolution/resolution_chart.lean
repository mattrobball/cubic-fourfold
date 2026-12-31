module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.resolution_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_resolution

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A toroidal chart of `Z₀` at `p` lifts to a toroidal chart of the functorial resolution of
`Z₀` at every point over `p`, compatibly with a toric morphism of the chart models. -/
@[blueprint "toroidal_chart_resolution"]
theorem ToroidalChartAtPoint.exists_resolution
    {Z₀ Z : Over 𝐒}
    [IsIntegral Z₀.left] [IsSeparated Z₀.hom] [LocallyOfFiniteType Z₀.hom] [QuasiCompact Z₀.hom]
    [IsIntegral Z.left] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (U₀ : Z₀.left.Opens) {p : Z₀.left} (c : ToroidalChartAtPoint Z₀ U₀ p) (r : Z ⟶ Z₀)
    (hr : letI : Z₀.left.Over 𝐒 := ⟨Z₀.hom⟩
      have : LocallyOfFiniteType (Z₀.left ↘ 𝐒) := inferInstanceAs (LocallyOfFiniteType Z₀.hom)
      have : QuasiCompact (Z₀.left ↘ 𝐒) := inferInstanceAs (QuasiCompact Z₀.hom)
      have : IsSeparated (Z₀.left ↘ 𝐒) := inferInstanceAs (IsSeparated Z₀.hom)
      ∃ i : Z.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).last,
        r.left = i.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).composite)
    (p' : Z.left) (hp' : r.left p' = p) :
    ∃ (c' : ToroidalChartAtPoint Z (r.left ⁻¹ᵁ U₀) p') (ρ : c'.chart.X.X ⟶ c.chart.X.X)
      (rV : c'.chart.V.toScheme ⟶ c.chart.V.toScheme),
      c'.chart.V = r.left ⁻¹ᵁ c.chart.V ∧
      IsToricMorphism (X := c'.chart.X.toComplex) (X' := c.chart.X.toComplex) ρ ∧
      IsPullback c'.chart.eta rV ρ.left c.chart.eta ∧
      c'.chart.V.ι ≫ r.left = rV ≫ c.chart.V.ι := by
  let : Z₀.left.Over 𝐒 := ⟨Z₀.hom⟩
  obtain ⟨i, hi⟩ := hr
  set V := c.chart.V with hVdef
  set X := c.chart.X with hXdef
  let : X.X.left.Over 𝐒 := ⟨X.X.hom⟩
  let : V.toScheme.Over 𝐒 := ⟨V.ι ≫ Z₀.hom⟩
  obtain ⟨Y, iY, ρ, hρ, hρtor, hρmem⟩ := exists_toricVarietyOver_resolution X
  have : LocallyOfFiniteType (Z₀.left ↘ 𝐒) := inferInstanceAs (LocallyOfFiniteType Z₀.hom)
  have : QuasiCompact (Z₀.left ↘ 𝐒) := inferInstanceAs (QuasiCompact Z₀.hom)
  have : IsSeparated (Z₀.left ↘ 𝐒) := inferInstanceAs (IsSeparated Z₀.hom)
  have : CompactSpace Z₀.left :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace Z₀.hom
  have : AlgebraicGeometry.IsNoetherian Z₀.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian Z₀.hom }
  have : Nonempty V.toScheme := ⟨⟨p, c.chart.p_mem_V⟩⟩
  have : AlgebraicGeometry.IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : CompactSpace V.toScheme :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (V : Set Z₀.left))
  have : LocallyOfFiniteType (V.toScheme ↘ 𝐒) :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ Z₀.hom))
  have : QuasiCompact (V.toScheme ↘ 𝐒) :=
    (quasiCompact_iff_compactSpace (V.ι ≫ Z₀.hom)).2 ‹_›
  have : IsSeparated (V.toScheme ↘ 𝐒) := inferInstanceAs (IsSeparated (V.ι ≫ Z₀.hom))
  have : AlgebraicGeometry.IsIntegral X.X.left := X.integral
  have : LocallyOfFiniteType (X.X.left ↘ 𝐒) := X.locallyOfFiniteType
  have : QuasiCompact (X.X.left ↘ 𝐒) := X.quasiCompact
  have : IsSeparated (X.X.left ↘ 𝐒) := X.separated
  have : V.ι.IsOver 𝐒 := ⟨rfl⟩
  have : c.chart.eta.IsOver 𝐒 := ⟨c.chart.eta_over_base⟩
  have : Etale c.chart.eta := c.chart.eta_etale
  obtain ⟨L₁, h₁⟩ := functorialResolution_exists_isPullback (X := Z₀.left) (Y := V.toScheme) V.ι
  obtain ⟨L₂, h₂⟩ :=
    functorialResolution_exists_isPullback (X := X.X.left) (Y := V.toScheme) c.chart.eta
  have h₀ : IsPullback i.inv ((Hironaka.Resolution.BRFunctor ℂ).seq Z₀.left).composite r.left (𝟙 Z₀.left) :=
    IsPullback.of_horiz_isIso ⟨by rw [hi, i.inv_hom_id_assoc, Category.comp_id]⟩
  have h₃ := h₁.paste_horiz h₀
  rw [Category.comp_id] at h₃
  have h₄ : IsPullback (r.left ⁻¹ᵁ V).ι (r.left ∣_ V) r.left V.ι :=
    (isPullback_morphismRestrict r.left V).flip
  let φ := h₄.isoIsPullback _ _ h₃
  have hφ₂ : φ.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq V.toScheme).composite = r.left ∣_ V := h₄.isoIsPullback_hom_snd _ _ h₃
  have hφ : IsPullback φ.hom (r.left ∣_ V) ((Hironaka.Resolution.BRFunctor ℂ).seq V.toScheme).composite (𝟙 V.toScheme) :=
    IsPullback.of_horiz_isIso ⟨by rw [hφ₂, Category.comp_id]⟩
  have hY : IsPullback iY.inv ((Hironaka.Resolution.BRFunctor ℂ).seq X.X.left).composite ρ.left (𝟙 X.X.left) :=
    IsPullback.of_horiz_isIso ⟨by rw [hρ, iY.inv_hom_id_assoc, Category.comp_id]⟩
  let η' := φ.hom ≫ L₂ ≫ iY.inv
  have h₅ : IsPullback η' (r.left ∣_ V) ρ.left c.chart.eta := by
    have h := hφ.paste_horiz (h₂.paste_horiz hY)
    rwa [Category.comp_id, Category.id_comp] at h
  have hη' : Etale η' := MorphismProperty.of_isPullback (P := @Etale) h₅.flip inferInstance
  have hbase : η' ≫ Y.X.hom = (r.left ⁻¹ᵁ V).ι ≫ Z.hom := by
    rw [← Over.w ρ, ← Category.assoc, h₅.w, Category.assoc, c.chart.eta_over_base,
      ← Category.assoc, ← h₄.w, Category.assoc, Over.w r]
  have hp'V : p' ∈ r.left ⁻¹ᵁ V := by
    change r.left p' ∈ V
    rw [hp']
    exact c.chart.p_mem_V
  let c' : ToroidalChartAtPoint Z (r.left ⁻¹ᵁ U₀) p' :=
    { chart :=
        { V := r.left ⁻¹ᵁ V
          p_mem_V := hp'V
          X := Y
          eta := η'
          eta_over_base := hbase
          eta_etale := hη' }
      torus_preimage := fun x => by
        have e₁ : V.ι ((r.left ∣_ V) x) = r.left ((r.left ⁻¹ᵁ V).ι x) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
        have e₂ : ρ.left (η' x) = c.chart.eta ((r.left ∣_ V) x) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h₅.w]
        change r.left ((r.left ⁻¹ᵁ V).ι x) ∈ U₀ ↔ η' x ∈ Set.range Y.embedding.left
        rw [← e₁, ← hρmem, e₂]
        exact c.torus_preimage ((r.left ∣_ V) x) }
  exact ⟨c', ρ, r.left ∣_ V, rfl, hρtor, h₅, h₄.w⟩

end HodgeAtoms
