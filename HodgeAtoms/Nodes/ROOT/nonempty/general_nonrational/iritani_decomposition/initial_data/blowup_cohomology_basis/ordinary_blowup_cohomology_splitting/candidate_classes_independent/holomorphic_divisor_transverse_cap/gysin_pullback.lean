module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Complex.Orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.dual_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.normal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.thom_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_pullback

public section

open CategoryTheory AlgebraicTopology.Singular Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **Transverse pullback of the Gysin class of a complex hypersurface.** Let `b : P → X` and
`j : D → Y` be closed complex hypersurfaces of compact complex manifolds, given by real smooth
embeddings which are complex immersions, and let `f : X → Y` be holomorphic with
`f⁻¹(j(D)) = b(P)`, `f ∘ b = j ∘ a`, and inducing isomorphisms of complex normal spaces. Then
`f^* j_! α = b_! a^* α` for the complex Gysin maps of the fundamental classes normalized by
holomorphic charts. -/
theorem singularCohomologyMap_gysin_of_transverse (cP cD : ℕ) (P D X Y : Type)
    [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (Fin cP → ℂ) P] [IsManifold 𝓘(ℂ, Fin cP → ℂ) ω P]
    [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (Fin cD → ℂ) D] [IsManifold 𝓘(ℂ, Fin cD → ℂ) ω D]
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin (cP + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (cP + 1) → ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (Fin (cD + 1) → ℂ) Y] [IsManifold 𝓘(ℂ, Fin (cD + 1) → ℂ) ω Y]
    (a : P → D) (b : SmoothEmbedding 𝓘(ℝ, Fin cP → ℂ) 𝓘(ℝ, Fin (cP + 1) → ℂ) ∞ P X)
    (j : SmoothEmbedding 𝓘(ℝ, Fin cD → ℂ) 𝓘(ℝ, Fin (cD + 1) → ℂ) ∞ D Y) (f : X → Y)
    (ha : Continuous a) (hf : ContMDiff 𝓘(ℂ, Fin (cP + 1) → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) ω f)
    (hb : IsImmersion 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin (cP + 1) → ℂ) ω b)
    (hj : IsImmersion 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) ω j)
    (hcomm : ∀ p, f (b p) = j (a p)) (hexact : range b = f ⁻¹' range j) (h0 : (ω : ℕ∞ω) ≠ 0)
    (hNormal : ∀ p : P, ∃ hcarry :
        hb.tangentRange p h0 ≤ (hj.tangentRange (a p) h0).comap
          (mfderiv 𝓘(ℂ, Fin (cP + 1) → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) f (b p)).toLinearMap,
        Function.Bijective ((hb.tangentRange p h0).mapQ (hj.tangentRange (a p) h0)
          (mfderiv 𝓘(ℂ, Fin (cP + 1) → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) f (b p)).toLinearMap hcarry))
    (m : ℕ) (hmP : m ≤ 2 * cP) (hmD : m ≤ 2 * cD)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :
    letI := (complexChartTauOrientation cP P).choose
    letI := (complexChartTauOrientation cD D).choose
    letI := (complexChartTauOrientation (cP + 1) X).choose
    letI := (complexChartTauOrientation (cD + 1) Y).choose
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) (m + 2)
        (bettiOrientedGysinPushforward ℂ (2 * cD) (2 * (cD + 1)) D Y
          (complexChartTauOrientation cD D).choose_spec.choose
          (complexChartTauOrientation (cD + 1) Y).choose_spec.choose
          (TopCat.ofHom ⟨j, j.isEmbedding.continuous⟩) m (m + 2) (by omega) α) =
      bettiOrientedGysinPushforward ℂ (2 * cP) (2 * (cP + 1)) P X
        (complexChartTauOrientation cP P).choose_spec.choose
        (complexChartTauOrientation (cP + 1) X).choose_spec.choose
        (TopCat.ofHom ⟨b, b.isEmbedding.continuous⟩) m (m + 2) (by omega)
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨a, ha⟩) m α) := by
  have hP1 : IsManifold 𝓘(ℂ, Fin cP → ℂ) 1 P := .of_le (n := ω) le_top
  have hD1 : IsManifold 𝓘(ℂ, Fin cD → ℂ) 1 D := .of_le (n := ω) le_top
  have hX1 : IsManifold 𝓘(ℂ, Fin (cP + 1) → ℂ) 1 X := .of_le (n := ω) le_top
  have hY1 : IsManifold 𝓘(ℂ, Fin (cD + 1) → ℂ) 1 Y := .of_le (n := ω) le_top
  have hPr : IsManifold 𝓘(ℝ, Fin cP → ℂ) ω P := ComplexManifold.isManifold_real
  have hDr : IsManifold 𝓘(ℝ, Fin cD → ℂ) ω D := ComplexManifold.isManifold_real
  have hXr : IsManifold 𝓘(ℝ, Fin (cP + 1) → ℂ) ω X := ComplexManifold.isManifold_real
  have hYr : IsManifold 𝓘(ℝ, Fin (cD + 1) → ℂ) ω Y := ComplexManifold.isManifold_real
  have hPs : IsManifold 𝓘(ℝ, Fin cP → ℂ) ∞ P := .of_le (n := ω) le_top
  have hDs : IsManifold 𝓘(ℝ, Fin cD → ℂ) ∞ D := .of_le (n := ω) le_top
  have hXs : IsManifold 𝓘(ℝ, Fin (cP + 1) → ℂ) ∞ X := .of_le (n := ω) le_top
  have hYs : IsManifold 𝓘(ℝ, Fin (cD + 1) → ℂ) ∞ Y := .of_le (n := ω) le_top
  have hP1r : IsManifold 𝓘(ℝ, Fin cP → ℂ) 1 P := .of_le (n := ω) le_top
  have hD1r : IsManifold 𝓘(ℝ, Fin cD → ℂ) 1 D := .of_le (n := ω) le_top
  have hX1r : IsManifold 𝓘(ℝ, Fin (cP + 1) → ℂ) 1 X := .of_le (n := ω) le_top
  have hY1r : IsManifold 𝓘(ℝ, Fin (cD + 1) → ℂ) 1 Y := .of_le (n := ω) le_top
  have hX2 : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (cP + 1) → ℂ) X
  have hY2 : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (cD + 1) → ℂ) Y
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hC : finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  have hd (c : ℕ) : finrank ℝ (Fin c → ℂ) = 2 * c := by
    rw [finrank_real_of_complex, finrank_fin_fun]
  have hdim (c : ℕ) :
      finrank ℝ ℂ = finrank ℝ (Fin (c + 1) → ℂ) - finrank ℝ (Fin c → ℂ) := by
    rw [hd, hd, hC]; omega
  have hr (c : ℕ) : 2 * finrank ℂ (Fin c → ℂ) = 2 * c := by rw [finrank_fin_fun]
  have hr' (c : ℕ) : 2 * finrank ℂ (Fin (c + 1) → ℂ) = 2 * c + finrank ℝ ℂ := by
    rw [finrank_fin_fun, hC]; ring
  have h₀ : m + finrank ℝ ℂ = m + 2 := by rw [hC]
  have hbc : IsClosed (range b) := (isCompact_range b.isEmbedding.continuous).isClosed
  have hjc : IsClosed (range j) := (isCompact_range j.isEmbedding.continuous).isClosed
  have hmaps : MapsTo f (range b)ᶜ (range j)ᶜ := fun x hx h ↦ hx (hexact ▸ h)
  obtain ⟨WJ, -, ΦJ, hΦJ⟩ := j.exists_isNormalizedTube_subset (P := ℂ) (hdim cD) isOpen_univ
    (subset_univ _)
  obtain ⟨WB, hWB, ΦB, hΦB⟩ := b.exists_isNormalizedTube_subset (P := ℂ) (hdim cP)
    (WJ.isOpen.preimage hf.continuous) (by
      rintro _ ⟨p, rfl⟩
      rw [mem_preimage, hcomm]
      exact SmoothEmbedding.range_subset_of_apply_zeroSection j hn (hdim cD) ΦJ
        hΦJ.apply_zeroSection (mem_range_self _))
  have hfd (x : X) : MDifferentiableAt 𝓘(ℂ, Fin (cP + 1) → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) f x :=
    hf.mdifferentiableAt h0
  have hψ (p : P) : ∃ ψ : b.isImmersion.NormalSpace p hn ≃L[ℝ] j.isImmersion.NormalSpace (a p) hn,
      ∀ v : Fin (cP + 1) → ℂ, j.isImmersion.normalClassL (a p) hn
          ((mfderiv 𝓘(ℝ, Fin (cP + 1) → ℂ) 𝓘(ℝ, Fin (cD + 1) → ℂ) f (b p) :
            (Fin (cP + 1) → ℂ) →L[ℝ] (Fin (cD + 1) → ℂ)) v) =
        ψ (b.isImmersion.normalClassL p hn v) := by
    obtain ⟨hcarry, hbij⟩ := hNormal p
    exact exists_normalSpace_equiv hb hj h0 b j rfl rfl hn p (a p) (hfd _) hcarry hbij
  choose ψ hψ using hψ
  let := b.normalSpaceFiberBundle hn (hdim cP)
  let := b.normalSpaceVectorBundle hn (hdim cP)
  let := j.normalSpaceFiberBundle hn (hdim cD)
  let := j.normalSpaceVectorBundle hn (hdim cD)
  have hrel := singularCohomologyMap_relDualClassOf (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
    (M := 𝟙_ (ModuleCat.{0} ℂ)) b j hn (hdim cP) (hdim cD) hbc hjc
    ((ContMDiff.of_le (m := ∞) hf le_top).restrictScalars' ℝ) hmaps a hcomm ψ hψ _ _
    (fun p ↦ singularCohomologyMap_fiber_complexThomClass
      (b.normalOrientation hn (hdim cP)
        ((complexManifoldOrientation (Fin (cP + 1) → ℂ) X).reindex (finCongr (hr' cP)))
        ((complexManifoldOrientation (Fin cP → ℂ) P).reindex (finCongr (hr cP))))
      (j.normalOrientation hn (hdim cD)
        ((complexManifoldOrientation (Fin (cD + 1) → ℂ) Y).reindex (finCongr (hr' cD)))
        ((complexManifoldOrientation (Fin cD → ℂ) D).reindex (finCongr (hr cD)))) rfl (ψ p)
      (map_normalOrientation_complex b j hn (hdim cP) (hdim cD) p (a p)
        (hb.isDiffImmersionAt h0 p).mdifferentiableAt
        (hj.isDiffImmersionAt h0 (a p)).mdifferentiableAt (hfd _) (ψ p) (hψ p) (hr cP) (hr' cP)
        (hr cD) (hr' cD)))
  obtain ⟨Θ, hΘ⟩ := exists_singularCohomologyMap_tube_eq j hn (hdim cD) ΦJ hΦJ.apply_zeroSection
    hjc ((thomPair ℂ (fun x ↦ j.isImmersion.NormalSpace x hn)).singularCup ℂ
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom m (finrank ℝ ℂ) (m + 2)
        h₀ (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj ℂ _⟩) m α)
        (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
          (thomPair ℂ (fun x ↦ j.isImmersion.NormalSpace x hn))).1.2 (finrank ℝ ℂ)).hom
          (TopPair.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            _ _ _ _ ((j.normalOrientation hn (hdim cD)
              ((complexManifoldOrientation (Fin (cD + 1) → ℂ) Y).reindex (finCongr (hr' cD)))
              ((complexManifoldOrientation (Fin cD → ℂ) D).reindex
                (finCongr (hr cD)))).canonicalThomClass rfl))))
  have hpull := singularCohomologyMap_tube_pullback b j hn (hdim cP) (hdim cD) ΦB ΦJ hΦB hΦJ hbc
    hjc hf.continuous hWB hmaps ha hcomm _ _ hrel h₀ α Θ hΘ
  have hJ := singularCohomologyπ_eq_neg_gysin cD D Y j hn (hdim cD) hC ΦJ hΦJ (hr' cD) (hr cD)
    hmD h₀ α Θ hΘ
  have hB := singularCohomologyπ_eq_neg_gysin cP P X b hn (hdim cP) hC ΦB hΦB (hr' cP) (hr cP)
    hmP h₀ _ _ hpull
  have hnat := TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap
    (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ) (M := 𝟙_ (ModuleCat.{0} ℂ)) (X := TopCat.of X)
    (Y := TopCat.of Y) (TopCat.ofHom ⟨f, hf.continuous⟩) hmaps (m + 2) Θ
  have h := (congrArg (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
    (M := 𝟙_ (ModuleCat.{0} ℂ)) (TopCat.ofHom ⟨f, hf.continuous⟩) (m + 2)) hJ).symm.trans
    (hnat.symm.trans hB)
  exact neg_injective ((map_neg (ModuleCat.Hom.hom (TopCat.singularCohomologyMap
    (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ) (M := 𝟙_ (ModuleCat.{0} ℂ))
    (TopCat.ofHom ⟨f, hf.continuous⟩) (m + 2))) _).symm.trans h)

end HodgeAtoms
