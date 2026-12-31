module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.cap_general
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.complex_tube_cap_general

public section

open CategoryTheory AlgebraicTopology.Singular Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Capping with the complex fundamental class of a compact oriented manifold is injective on
complex cohomology (Poincaré duality). -/
private theorem complexCap_injective (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (oM : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (p q : ℕ) (h : p + q = n) :
    Function.Injective (fun β : (TopCat.of M).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) p =>
      (complexCoefficientCap (TopCat.of M) p q n h β).hom
        (coefficientFundamentalClass ℂ n M oM)) := by
  intro β₁ β₂ hβ
  classical
  let cM := Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of M)
  have hcM : cM = bettiHcCochainIso ℂ (TopCat.of M) :=
    betti_hc_cochain_comparison_unique ℂ (TopCat.of M) cM
      ((Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 (TopCat.of M))
  let eM := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
    p).mapIso cM).toLinearEquiv
  have compareM (k : ℕ) (hk : p + q = k)
      (z : Homology ℂ (TopCat.of M) k)
      (β : (TopCat.of M).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p) :
      (complexCoefficientCap (TopCat.of M) p q k hk β).hom z =
        standardCapCohomologyLinear ℂ (TopCat.of M) p q (eM β)
          (cast (congrArg (fun i => (Homology ℂ (TopCat.of M) i : Type)) hk.symm) z) := by
    subst k
    exact singularCapCohomologyModelComparison ℂ (TopCat.of M) p q β z
  apply eM.injective
  apply (capFundamentalClass_bijective ℂ n M oM p q h).injective
  simp only [capFundamentalClass_standard]
  rw [← compareM n h (coefficientFundamentalClass ℂ n M oM) β₁,
    ← compareM n h (coefficientFundamentalClass ℂ n M oM) β₂]
  exact hβ

/-- **The Gysin map of a complex submanifold of arbitrary positive complex codimension `k`
through a tube.** In the setting of `singularCap_complexTube_general`, if a relative class `Θ`
restricts to `π^*ψ ⌣ u` on a normalized tube of `N` in `X`, then the image of `Θ` in the
cohomology of `X` is `(-1)^k • f_!ψ`, for the Gysin map of the fundamental classes normalized
by holomorphic charts. -/
theorem singularCohomologyπ_eq_smul_gysin_general {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (c k : ℕ) (hk : 0 < k) (N X : Type)
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (Fin c → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin c → ℂ) ω N] [IsManifold 𝓘(ℂ, Fin c → ℂ) 1 N]
    [IsManifold 𝓘(ℝ, Fin c → ℂ) 1 N] [IsManifold 𝓘(ℝ, Fin c → ℂ) ∞ N]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (Fin (k + c) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (k + c) → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin (k + c) → ℂ) 1 X]
    [IsManifold 𝓘(ℝ, Fin (k + c) → ℂ) 1 X] [IsManifold 𝓘(ℝ, Fin (k + c) → ℂ) ∞ X]
    (f : SmoothEmbedding 𝓘(ℝ, Fin c → ℂ) 𝓘(ℝ, Fin (k + c) → ℂ) ∞ N X)
    (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ (Fin (k + c) → ℂ) - finrank ℝ (Fin c → ℂ))
    (hP : finrank ℝ P = 2 * k) {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)
        ≃ₘ^∞⟮𝓘(ℝ, Fin c → ℂ).prod 𝓘(ℝ, P), 𝓘(ℝ, Fin (k + c) → ℂ)⟯ W)
    (hΦ : f.IsNormalizedTube hn hdim Φ)
    (hX : 2 * finrank ℂ (Fin (k + c) → ℂ) = 2 * c + finrank ℝ P)
    (hN : 2 * finrank ℂ (Fin c → ℂ) = 2 * c)
    {m : ℕ} (hm : m ≤ 2 * c) (h₀ : m + finrank ℝ P = m + 2 * k)
    (ψ : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) m)
    (Θ : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology
      (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) (m + 2 * k))
    (hΘ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TopPair.singularCohomologyMap ((f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ) (m + 2 * k) Θ =
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCup ℂ
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom m (finrank ℝ P) (m + 2 * k)
        h₀ (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩) m ψ)
        (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
          (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))).1.2 (finrank ℝ P)).hom
          (TopPair.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            _ _ _ _ ((f.normalOrientation hn hdim
              ((complexManifoldOrientation (Fin (k + c) → ℂ) X).reindex (finCongr hX))
              ((complexManifoldOrientation (Fin c → ℂ) N).reindex
                (finCongr hN))).canonicalThomClass rfl)))) :
    letI := (complexChartTauOrientation (k + c) X).choose
    letI := (complexChartTauOrientation c N).choose
    (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ
        (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) (m + 2 * k) Θ =
      (-1 : ℂ) ^ k • bettiOrientedGysinPushforward ℂ (2 * c) (2 * (k + c)) N X
        (complexChartTauOrientation c N).choose_spec.choose
        (complexChartTauOrientation (k + c) X).choose_spec.choose
        (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) m (m + 2 * k) (by omega) ψ := by
  let _ := (complexChartTauOrientation (k + c) X).choose
  let _ := (complexChartTauOrientation c N).choose
  have hsub := SmoothEmbedding.range_subset_of_apply_zeroSection f hn hdim Φ hΦ.apply_zeroSection
  have himage : Subtype.val '' (Subtype.val ⁻¹' range f : Set W) = range f :=
    image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hsub hx⟩, rfl⟩
  have hK : IsCompact (Subtype.val ⁻¹' range f : Set W) :=
    W.isOpenEmbedding'.isInducing.isCompact_iff.2
      (Eq.mpr (congrArg IsCompact himage) (isCompact_range f.isEmbedding.continuous))
  have hcap := singularCap_complexTube_general c k hk N X f hn hdim hP Φ hΦ hK hX hN h₀
    (q := 2 * c - m) (by omega) (by omega) ψ Θ hΘ
  have hgys := bettiOrientedGysin_cap (2 * c) (2 * (k + c)) N X
    (complexChartTauOrientation c N).choose_spec.choose
    (complexChartTauOrientation (k + c) X).choose_spec.choose
    (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) m (m + 2 * k) (by omega) hm ψ
  apply complexCap_injective (2 * (k + c)) X
    (complexChartTauOrientation (k + c) X).choose_spec.choose (m + 2 * k)
    (2 * c - m) (by omega)
  refine hcap.trans ?_
  refine Eq.trans (congrArg ((-1 : ℂ) ^ k • ·) hgys) ?_
  exact (congrArg (fun F ↦ (ModuleCat.Hom.hom F)
    (coefficientFundamentalClass ℂ (2 * (k + c)) X
      (complexChartTauOrientation (k + c) X).choose_spec.choose))
    (map_smul ((TopCat.of X).singularCap (C := ModuleCat ℂ) (R := ModuleCat.of ℂ ℂ)
      (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
      (P := ModuleCat.of ℂ ℂ) ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
      (m + 2 * k) (2 * c - m) (2 * (k + c)) (by omega)) ((-1 : ℂ) ^ k) _)).symm

end HodgeAtoms
