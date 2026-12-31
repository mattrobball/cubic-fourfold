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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_gysin_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_pullback

public section

open CategoryTheory AlgebraicTopology.Singular Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **Transverse pullback of the Gysin class of a complex submanifold of arbitrary positive
complex codimension `k`.** Let `b : P → X` and `j : D → Y` be closed complex submanifolds of
compact complex manifolds, of complex codimension `k`, given by real smooth embeddings which
are complex immersions, and let `f : X → Y` be holomorphic with `f⁻¹(j(D)) = b(P)`,
`f ∘ b = j ∘ a`, and inducing isomorphisms of complex normal spaces. Then `f^* j_! α =
b_! a^* α` for the complex Gysin maps of the fundamental classes normalized by holomorphic
charts. -/
theorem singularCohomologyMap_gysin_of_transverse_general (cP cD k : ℕ) (hk : 0 < k) (P D X Y : Type)
    [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (Fin (2 * cP) → ℝ) P]
    [ChartedSpace (Fin cP → ℂ) P] [IsManifold 𝓘(ℂ, Fin cP → ℂ) ω P]
    [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (Fin (2 * cD) → ℝ) D]
    [ChartedSpace (Fin cD → ℂ) D] [IsManifold 𝓘(ℂ, Fin cD → ℂ) ω D]
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin (2 * (k + cP)) → ℝ) X]
    [ChartedSpace (Fin (k + cP) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (k + cP) → ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (Fin (2 * (k + cD)) → ℝ) Y]
    [ChartedSpace (Fin (k + cD) → ℂ) Y] [IsManifold 𝓘(ℂ, Fin (k + cD) → ℂ) ω Y]
    (a : P → D) (b : SmoothEmbedding 𝓘(ℝ, Fin cP → ℂ) 𝓘(ℝ, Fin (k + cP) → ℂ) ∞ P X)
    (j : SmoothEmbedding 𝓘(ℝ, Fin cD → ℂ) 𝓘(ℝ, Fin (k + cD) → ℂ) ∞ D Y) (f : X → Y)
    (ha : Continuous a) (hf : ContMDiff 𝓘(ℂ, Fin (k + cP) → ℂ) 𝓘(ℂ, Fin (k + cD) → ℂ) ω f)
    (hb : IsImmersion 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin (k + cP) → ℂ) ω b)
    (hj : IsImmersion 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin (k + cD) → ℂ) ω j)
    (hcomm : ∀ p, f (b p) = j (a p)) (hexact : range b = f ⁻¹' range j) (h0 : (ω : ℕ∞ω) ≠ 0)
    (hNormal : ∀ p : P, ∃ hcarry :
        hb.tangentRange p h0 ≤ (hj.tangentRange (a p) h0).comap
          (mfderiv 𝓘(ℂ, Fin (k + cP) → ℂ) 𝓘(ℂ, Fin (k + cD) → ℂ) f (b p)).toLinearMap,
        Function.Bijective ((hb.tangentRange p h0).mapQ (hj.tangentRange (a p) h0)
          (mfderiv 𝓘(ℂ, Fin (k + cP) → ℂ) 𝓘(ℂ, Fin (k + cD) → ℂ) f (b p)).toLinearMap hcarry))
    (m : ℕ) (hmP : m ≤ 2 * cP) (hmD : m ≤ 2 * cD)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :
    letI := (complexChartTauOrientation cP P).choose
    letI := (complexChartTauOrientation cD D).choose
    letI := (complexChartTauOrientation (k + cP) X).choose
    letI := (complexChartTauOrientation (k + cD) Y).choose
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) (m + 2 * k)
        (bettiOrientedGysinPushforward ℂ (2 * cD) (2 * (k + cD)) D Y
          (complexChartTauOrientation cD D).choose_spec.choose
          (complexChartTauOrientation (k + cD) Y).choose_spec.choose
          (TopCat.ofHom ⟨j, j.isEmbedding.continuous⟩) m (m + 2 * k) (by omega) α) =
      bettiOrientedGysinPushforward ℂ (2 * cP) (2 * (k + cP)) P X
        (complexChartTauOrientation cP P).choose_spec.choose
        (complexChartTauOrientation (k + cP) X).choose_spec.choose
        (TopCat.ofHom ⟨b, b.isEmbedding.continuous⟩) m (m + 2 * k) (by omega)
        ((TopCat.singularCohomologyMap (TopCat.ofHom ⟨a, ha⟩) m).hom α) := by
  have hP1 : IsManifold 𝓘(ℂ, Fin cP → ℂ) 1 P := .of_le (n := ω) le_top
  have hD1 : IsManifold 𝓘(ℂ, Fin cD → ℂ) 1 D := .of_le (n := ω) le_top
  have hX1 : IsManifold 𝓘(ℂ, Fin (k + cP) → ℂ) 1 X := .of_le (n := ω) le_top
  have hY1 : IsManifold 𝓘(ℂ, Fin (k + cD) → ℂ) 1 Y := .of_le (n := ω) le_top
  have hPr : IsManifold 𝓘(ℝ, Fin cP → ℂ) ω P := ComplexManifold.isManifold_real
  have hDr : IsManifold 𝓘(ℝ, Fin cD → ℂ) ω D := ComplexManifold.isManifold_real
  have hXr : IsManifold 𝓘(ℝ, Fin (k + cP) → ℂ) ω X := ComplexManifold.isManifold_real
  have hYr : IsManifold 𝓘(ℝ, Fin (k + cD) → ℂ) ω Y := ComplexManifold.isManifold_real
  have hPs : IsManifold 𝓘(ℝ, Fin cP → ℂ) ∞ P := .of_le (n := ω) le_top
  have hDs : IsManifold 𝓘(ℝ, Fin cD → ℂ) ∞ D := .of_le (n := ω) le_top
  have hXs : IsManifold 𝓘(ℝ, Fin (k + cP) → ℂ) ∞ X := .of_le (n := ω) le_top
  have hYs : IsManifold 𝓘(ℝ, Fin (k + cD) → ℂ) ∞ Y := .of_le (n := ω) le_top
  have hP1r : IsManifold 𝓘(ℝ, Fin cP → ℂ) 1 P := .of_le (n := ω) le_top
  have hD1r : IsManifold 𝓘(ℝ, Fin cD → ℂ) 1 D := .of_le (n := ω) le_top
  have hX1r : IsManifold 𝓘(ℝ, Fin (k + cP) → ℂ) 1 X := .of_le (n := ω) le_top
  have hY1r : IsManifold 𝓘(ℝ, Fin (k + cD) → ℂ) 1 Y := .of_le (n := ω) le_top
  have hX2 : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (k + cP) → ℂ) X
  have hY2 : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (k + cD) → ℂ) Y
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hC : finrank ℝ (Fin k → ℂ) = 2 * k := by
    rw [finrank_real_of_complex, finrank_fin_fun]
  have hd (c : ℕ) : finrank ℝ (Fin c → ℂ) = 2 * c := by
    rw [finrank_real_of_complex, finrank_fin_fun]
  have hdim (c : ℕ) :
      finrank ℝ (Fin k → ℂ) = finrank ℝ (Fin (k + c) → ℂ) - finrank ℝ (Fin c → ℂ) := by
    simp only [finrank_real_of_complex, finrank_fin_fun]; omega
  have hr (c : ℕ) : 2 * finrank ℂ (Fin c → ℂ) = 2 * c := by rw [finrank_fin_fun]
  have hr' (c : ℕ) : 2 * finrank ℂ (Fin (k + c) → ℂ) = 2 * c + finrank ℝ (Fin k → ℂ) := by
    simp only [finrank_real_of_complex, finrank_fin_fun]; ring
  have h₀ : m + finrank ℝ (Fin k → ℂ) = m + 2 * k := by rw [hC]
  have hbc : IsClosed (range b) := (isCompact_range b.isEmbedding.continuous).isClosed
  have hjc : IsClosed (range j) := (isCompact_range j.isEmbedding.continuous).isClosed
  have hmaps : MapsTo f (range b)ᶜ (range j)ᶜ := fun x hx h ↦ hx (hexact ▸ h)
  obtain ⟨WJ, -, ΦJ, hΦJ⟩ := j.exists_isNormalizedTube_subset (P := Fin k → ℂ) (hdim cD) isOpen_univ
    (subset_univ _)
  obtain ⟨WB, hWB, ΦB, hΦB⟩ := b.exists_isNormalizedTube_subset (P := Fin k → ℂ) (hdim cP)
    (WJ.isOpen.preimage hf.continuous) (by
      rintro _ ⟨p, rfl⟩
      rw [mem_preimage, hcomm]
      exact SmoothEmbedding.range_subset_of_apply_zeroSection j hn (hdim cD) ΦJ
        hΦJ.apply_zeroSection (mem_range_self _))
  have hfd (x : X) : MDifferentiableAt 𝓘(ℂ, Fin (k + cP) → ℂ) 𝓘(ℂ, Fin (k + cD) → ℂ) f x :=
    hf.mdifferentiableAt h0
  have hψ (p : P) : ∃ ψ : b.isImmersion.NormalSpace p hn ≃L[ℝ] j.isImmersion.NormalSpace (a p) hn,
      ∀ v : Fin (k + cP) → ℂ, j.isImmersion.normalClassL (a p) hn
          ((mfderiv 𝓘(ℝ, Fin (k + cP) → ℂ) 𝓘(ℝ, Fin (k + cD) → ℂ) f (b p) :
            (Fin (k + cP) → ℂ) →L[ℝ] (Fin (k + cD) → ℂ)) v) =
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
        ((complexManifoldOrientation (Fin (k + cP) → ℂ) X).reindex (finCongr (hr' cP)))
        ((complexManifoldOrientation (Fin cP → ℂ) P).reindex (finCongr (hr cP))))
      (j.normalOrientation hn (hdim cD)
        ((complexManifoldOrientation (Fin (k + cD) → ℂ) Y).reindex (finCongr (hr' cD)))
        ((complexManifoldOrientation (Fin cD → ℂ) D).reindex (finCongr (hr cD)))) rfl (ψ p)
      (map_normalOrientation_complex b j hn (hdim cP) (hdim cD) p (a p)
        (hb.isDiffImmersionAt h0 p).mdifferentiableAt
        (hj.isDiffImmersionAt h0 (a p)).mdifferentiableAt (hfd _) (ψ p) (hψ p) (hr cP) (hr' cP)
        (hr cD) (hr' cD)))
  obtain ⟨Θ, hΘ⟩ := exists_singularCohomologyMap_tube_eq j hn (hdim cD) ΦJ hΦJ.apply_zeroSection
    hjc ((thomPair (Fin k → ℂ) (fun x ↦ j.isImmersion.NormalSpace x hn)).singularCup ℂ
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom m (finrank ℝ (Fin k → ℂ)) (m + 2 * k)
        h₀ (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj (Fin k → ℂ) _⟩) m α)
        (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
          (thomPair (Fin k → ℂ) (fun x ↦ j.isImmersion.NormalSpace x hn))).1.2 (finrank ℝ (Fin k → ℂ))).hom
          (TopPair.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            _ _ _ _ ((j.normalOrientation hn (hdim cD)
              ((complexManifoldOrientation (Fin (k + cD) → ℂ) Y).reindex (finCongr (hr' cD)))
              ((complexManifoldOrientation (Fin cD → ℂ) D).reindex
                (finCongr (hr cD)))).canonicalThomClass rfl))))
  have hpull := singularCohomologyMap_tube_pullback b j hn (hdim cP) (hdim cD) ΦB ΦJ hΦB hΦJ hbc
    hjc hf.continuous hWB hmaps ha hcomm _ _ hrel h₀ α Θ hΘ
  have hJ := singularCohomologyπ_eq_smul_gysin_general cD k hk D Y j hn (hdim cD) hC ΦJ hΦJ (hr' cD) (hr cD)
    hmD h₀ α Θ hΘ
  have hB := singularCohomologyπ_eq_smul_gysin_general cP k hk P X b hn (hdim cP) hC ΦB hΦB (hr' cP) (hr cP)
    hmP h₀ _ _ hpull
  have hnat := TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap
    (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ) (M := 𝟙_ (ModuleCat.{0} ℂ)) (X := TopCat.of X)
    (Y := TopCat.of Y) (TopCat.ofHom ⟨f, hf.continuous⟩) hmaps (m + 2 * k) Θ
  have h := (congrArg (TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) (m + 2 * k)) hJ).symm.trans
    (hnat.symm.trans hB)
  exact smul_right_injective _ (pow_ne_zero k (by norm_num))
    ((map_smul (ModuleCat.Hom.hom (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ) (M := 𝟙_ (ModuleCat.{0} ℂ))
      (TopCat.ofHom ⟨f, hf.continuous⟩) (m + 2 * k))) ((-1 : ℂ) ^ k) _).symm.trans h)

end HodgeAtoms