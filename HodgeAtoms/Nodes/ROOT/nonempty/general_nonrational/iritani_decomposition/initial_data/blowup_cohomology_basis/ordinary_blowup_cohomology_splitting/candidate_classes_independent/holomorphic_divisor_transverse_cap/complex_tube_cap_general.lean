module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import SymplecticGeometry.Geometry.Manifold.Orientation.Reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.fundamental_sign

public section

open CategoryTheory AlgebraicTopology.Singular Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **Cap product with a class supported on the tube of a complex submanifold of arbitrary
positive complex codimension `k`.** Let `N` be a compact complex manifold of dimension `c`,
embedded in the compact complex manifold `X` of dimension `c + k`, with a normalized tube, and
let `u` be the complex image of the Thom class of the normal bundle, oriented by the complex
structures. If a relative class `Θ` restricts to `π^*ψ ⌣ u` on the tube, then the cap product
of `Θ` with the fundamental class of `X` is `-f_*(ψ ⌢ [N])`, for the fundamental classes
normalized by holomorphic charts. -/
theorem singularCap_complexTube_general {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (c k : ℕ) (hk : 0 < k) (N X : Type)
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
    (hK : IsCompact (Subtype.val ⁻¹' range f : Set W))
    (hX : 2 * finrank ℂ (Fin (k + c) → ℂ) = 2 * c + finrank ℝ P)
    (hN : 2 * finrank ℂ (Fin c → ℂ) = 2 * c)
    {r s q : ℕ} (h₀ : r + finrank ℝ P = s) (h₁ : s + q = 2 * (k + c)) (h₃ : r + q = 2 * c)
    (ψ : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) r)
    (Θ : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology
      (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s)
    (hΘ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TopPair.singularCohomologyMap ((f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ) s Θ =
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCup ℂ
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom r (finrank ℝ P) s h₀
        (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩) r ψ)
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
    (TopCat.of X).singularCap ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom s q (2 * (k + c)) h₁
        ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ
          (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s Θ)
        (coefficientFundamentalClass ℂ (2 * (k + c)) X
          (complexChartTauOrientation (k + c) X).choose_spec.choose) =
      (-1 : ℂ) ^ k • (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj
        (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩)
        ((TopCat.of N).singularCap ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom r q (2 * c) h₃ ψ
          (coefficientFundamentalClass ℂ (2 * c) N
            (complexChartTauOrientation c N).choose_spec.choose))) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hev : Even (finrank ℝ P) := ⟨k, by rw [hP]; ring⟩
  have hd (j : ℕ) : finrank ℝ (Fin (j + 1) → ℂ) = 2 * j + 1 + 1 := by
    rw [finrank_real_of_complex, finrank_fin_fun]; ring
  have hr (j : ℕ) : 2 * finrank ℂ (Fin (j + 1) → ℂ) = 2 * j + 1 + 1 := by
    rw [finrank_fin_fun]; ring
  cases k with
  | zero => omega
  | succ k' =>
    cases c with
    | zero =>
      have hE : finrank ℝ (Fin 0 → ℂ) = 0 := finrank_zero_of_subsingleton
      have hz := map_proj_complexCap_tubeFundamentalClass_zero Φ hK hΦ (r := 2 * k' + 1) hE
        (by omega) (by rw [finrank_real_of_complex, finrank_fin_fun]; ring) (by omega) (by omega)
        ((complexManifoldOrientation (Fin ((k' + 1) + 0) → ℂ) X).reindex (finCongr hX))
        ((complexManifoldOrientation (Fin 0 → ℂ) N).reindex (finCongr hN))
      have h := singularCap_tube_fundamentalClassOver f hn hdim Φ hΦ.apply_zeroSection hK hev h₀
        h₁ (by omega) h₃ _
        (by rw [finrank_real_of_complex, finrank_fin_fun]) _ _ hz ψ Θ hΘ
      rw [Manifold.Orientation.reindex_finCongr_reindex_finCongr] at h
      rw [coefficientFundamentalClass_complexChart_succ k' X (hr k') (hd k'),
        coefficientFundamentalClass_complexChart_zero N hN hE]
      simp only [map_smul]
      exact congrArg (fun z ↦ (-1 : ℂ) ^ (k' + 1) • z) h
    | succ c' =>
      have hz := map_proj_complexCap_tubeFundamentalClass Φ hK hΦ (m := 2 * c' + 1)
        (r := 2 * k' + 1) (d := 2 * ((k' + 1) + (c' + 1)) - 1) (hd c') (by omega)
        (by rw [finrank_real_of_complex, finrank_fin_fun]; omega) (by omega) (by omega)
        ((complexManifoldOrientation (Fin ((k' + 1) + (c' + 1)) → ℂ) X).reindex (finCongr hX))
        ((complexManifoldOrientation (Fin (c' + 1) → ℂ) N).reindex (finCongr hN))
      have h := singularCap_tube_fundamentalClassOver f hn hdim Φ hΦ.apply_zeroSection hK hev h₀
        h₁ (by omega) h₃ _
        (by rw [finrank_real_of_complex, finrank_fin_fun]) _ _ hz ψ Θ hΘ
      rw [Manifold.Orientation.reindex_finCongr_reindex_finCongr] at h
      have hX := coefficientFundamentalClass_complexChart_succ (k' + 1 + c') X
        (hr (k' + 1 + c')) (hd (k' + 1 + c'))
      have hN := coefficientFundamentalClass_complexChart_succ c' N (hr c') (hd c')
      refine Eq.trans (congrArg (fun z ↦ (TopCat.of X).singularCap ℂ
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom s q
        (2 * ((k' + 1) + (c' + 1))) h₁
        ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ
          (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s Θ) z) hX) ?_
      rw [hN]
      simp only [map_smul, smul_smul, ← pow_add]
      have h2 := congrArg (fun z ↦ (-1 : ℂ) ^ ((k' + 1 + c') + 1) • z) h
      refine h2.trans ?_
      rw [show (k' + 1 + c') + 1 = (k' + 1) + (c' + 1) from by omega]

end HodgeAtoms
