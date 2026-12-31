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

/-- The sign in `singularCap_complexTube`: two linear maps applied to classes which carry the
signs `(-1)^(c + 1)` and `(-1)^c`. -/
private theorem apply_neg_one_pow_smul {A B A' B' : ModuleCat.{0} ℂ} (F : A ⟶ B) (G : A' ⟶ B')
    (H : B' ⟶ B) (a : A) (a' : A') (c : ℕ) (h : F a = H (G a')) :
    F ((-1 : ℂ) ^ (c + 1) • a) = -(H (G ((-1 : ℂ) ^ c • a'))) := by
  refine (LinearMap.map_smul F.hom _ a).trans (Eq.trans ?_ (congrArg Neg.neg
    ((congrArg H.hom (LinearMap.map_smul G.hom _ a')).trans
      (LinearMap.map_smul H.hom _ _))).symm)
  rw [pow_succ, mul_neg_one, neg_smul]
  exact congrArg (fun x ↦ -((-1 : ℂ) ^ c • x)) h

/-- **Cap product with a class supported on the tube of a complex hypersurface.** Let `N` be a
compact complex manifold of dimension `c`, embedded in the compact complex manifold `X` of
dimension `c + 1`, with a normalized tube, and let `u` be the complex image of the Thom class of
the normal bundle, oriented by the complex structures. If a relative class `Θ` restricts to
`π^*ψ ⌣ u` on the tube, then the cap product of `Θ` with the fundamental class of `X` is
`-f_*(ψ ⌢ [N])`, for the fundamental classes normalized by holomorphic charts. -/
theorem singularCap_complexTube {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (c : ℕ) (N X : Type)
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (Fin c → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin c → ℂ) ω N] [IsManifold 𝓘(ℂ, Fin c → ℂ) 1 N]
    [IsManifold 𝓘(ℝ, Fin c → ℂ) 1 N] [IsManifold 𝓘(ℝ, Fin c → ℂ) ∞ N]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (Fin (c + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) 1 X]
    [IsManifold 𝓘(ℝ, Fin (c + 1) → ℂ) 1 X] [IsManifold 𝓘(ℝ, Fin (c + 1) → ℂ) ∞ X]
    (f : SmoothEmbedding 𝓘(ℝ, Fin c → ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) ∞ N X)
    (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ (Fin (c + 1) → ℂ) - finrank ℝ (Fin c → ℂ))
    (hP : finrank ℝ P = 1 + 1) {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)
        ≃ₘ^∞⟮𝓘(ℝ, Fin c → ℂ).prod 𝓘(ℝ, P), 𝓘(ℝ, Fin (c + 1) → ℂ)⟯ W)
    (hΦ : f.IsNormalizedTube hn hdim Φ)
    (hK : IsCompact (Subtype.val ⁻¹' range f : Set W))
    (hX : 2 * finrank ℂ (Fin (c + 1) → ℂ) = 2 * c + finrank ℝ P)
    (hN : 2 * finrank ℂ (Fin c → ℂ) = 2 * c)
    {r s q : ℕ} (h₀ : r + finrank ℝ P = s) (h₁ : s + q = 2 * (c + 1)) (h₃ : r + q = 2 * c)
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
              ((complexManifoldOrientation (Fin (c + 1) → ℂ) X).reindex (finCongr hX))
              ((complexManifoldOrientation (Fin c → ℂ) N).reindex
                (finCongr hN))).canonicalThomClass rfl)))) :
    letI := (complexChartTauOrientation (c + 1) X).choose
    letI := (complexChartTauOrientation c N).choose
    (TopCat.of X).singularCap ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom s q (2 * (c + 1)) h₁
        ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ
          (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s Θ)
        (coefficientFundamentalClass ℂ (2 * (c + 1)) X
          (complexChartTauOrientation (c + 1) X).choose_spec.choose) =
      -(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj
        (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩)
        ((TopCat.of N).singularCap ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom r q (2 * c) h₃ ψ
          (coefficientFundamentalClass ℂ (2 * c) N
            (complexChartTauOrientation c N).choose_spec.choose))) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hev : Even (finrank ℝ P) := ⟨1, hP⟩
  have hd (k : ℕ) : finrank ℝ (Fin (k + 1) → ℂ) = 2 * k + 1 + 1 := by
    rw [finrank_real_of_complex, finrank_fin_fun]; ring
  have hr (k : ℕ) : 2 * finrank ℂ (Fin (k + 1) → ℂ) = 2 * k + 1 + 1 := by
    rw [finrank_fin_fun]; ring
  cases c with
  | zero =>
    have hE : finrank ℝ (Fin 0 → ℂ) = 0 := finrank_zero_of_subsingleton
    have hz := map_proj_complexCap_tubeFundamentalClass_zero Φ hK hΦ (r := 1) hE hP (hd 0)
      (by omega) (by omega)
      ((complexManifoldOrientation (Fin (0 + 1) → ℂ) X).reindex (finCongr hX))
      ((complexManifoldOrientation (Fin 0 → ℂ) N).reindex (finCongr hN))
    have h := singularCap_tube_fundamentalClassOver f hn hdim Φ hΦ.apply_zeroSection hK hev h₀
      h₁ (by omega) h₃ _ (hd 0) _ _ hz ψ Θ hΘ
    rw [Manifold.Orientation.reindex_finCongr_reindex_finCongr] at h
    rw [coefficientFundamentalClass_complexChart_succ 0 X (hr 0) (hd 0),
      coefficientFundamentalClass_complexChart_zero N hN hE]
    have h' := apply_neg_one_pow_smul _ _ _ _ _ 0 h
    rw [pow_zero, one_smul] at h'
    exact h'
  | succ k =>
    have hz := map_proj_complexCap_tubeFundamentalClass Φ hK hΦ (m := 2 * k + 1) (r := 1)
      (d := 2 * (k + 1) + 1) (hd k) hP (hd (k + 1)) (by omega) (by omega)
      ((complexManifoldOrientation (Fin (k + 1 + 1) → ℂ) X).reindex (finCongr hX))
      ((complexManifoldOrientation (Fin (k + 1) → ℂ) N).reindex (finCongr hN))
    have h := singularCap_tube_fundamentalClassOver f hn hdim Φ hΦ.apply_zeroSection hK hev h₀
      h₁ (by omega) h₃ _ (hd (k + 1)) _ _ hz ψ Θ hΘ
    rw [Manifold.Orientation.reindex_finCongr_reindex_finCongr] at h
    rw [coefficientFundamentalClass_complexChart_succ (k + 1) X (hr (k + 1)) (hd (k + 1)),
      coefficientFundamentalClass_complexChart_succ k N (hr k) (hd k)]
    exact apply_neg_one_pow_smul _ _ _ _ _ (k + 1) h

end HodgeAtoms
