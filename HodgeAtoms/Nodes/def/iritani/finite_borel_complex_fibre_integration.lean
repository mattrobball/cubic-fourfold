module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Pushforward in Borel cohomology along an equivariant map from a space whose finite mixed
spaces are compact complex manifolds of complex dimension `d + s` to one whose finite mixed
spaces are compact complex manifolds of complex dimension `e + s`, for `e ≤ d`. It lowers degrees
by `2 (d - e)`: in degree `k` it is the Poincaré duality pushforward of the mixed map at stage
`k`, and it is zero when `k < 2 (d - e)`. By `finiteBorelComplexFibreIntegration_comp_lof_eq`, the
resulting map is independent of the chosen stage manifold structures and orientations. -/
@[blueprint "finite_borel_complex_fibre_integration"]
def finiteBorelComplexFibreIntegration
    {R : Type} [CommRing R]
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : e ≤ d)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e) :
    BorelCohomologyRing D R →ₗ[R] BorelCohomologyRing Y R := by
  classical
  refine DirectSum.toModule R ℕ _ fun k => ?_
  exact if hk : 2 * (d - e) ≤ k then by
    letI := (hD k).choose
    letI := (hD k).choose_spec.choose
    letI := (hD k).choose_spec.choose_spec.choose
    letI := (hD k).choose_spec.choose_spec.choose_spec.1
    letI := (hY k).choose
    letI := (hY k).choose_spec.choose
    letI := (hY k).choose_spec.choose_spec.choose
    letI := (hY k).choose_spec.choose_spec.choose_spec.1
    letI := complexChartRealCharts (d + k) (borelApproximation D k)
    letI := complexChartRealCharts (e + k) (borelApproximation Y k)
    let t := k - 2 * (d - e)
    let push := bettiOrientedGysinPushforward R (2 * (d + k)) (2 * (e + k))
      (borelApproximation D k) (borelApproximation Y k)
      (complexChartTauOrientationData (d + k) (borelApproximation D k))
      (complexChartTauOrientationData (e + k) (borelApproximation Y k))
      (borelApproximationMap f hf k) k t
      (by dsimp [t]; omega)
    exact (DirectSum.lof R ℕ _ t).comp
      ((borelStabilityEquiv (ModuleCat.of R R) Y t k (Nat.sub_le _ _)).toLinearMap.comp
        (push.comp (borelStabilityEquiv (ModuleCat.of R R) D k k le_rfl).symm.toLinearMap))
  else 0

/-- Choice-independence of `finiteBorelComplexFibreIntegration` in degree `k ≥ 2 (d - e)`:
for any compact Hausdorff complex analytic manifold structures on the stage-`k` Borel
approximations of `D` and `Y` whose homogeneous-coordinate trivializations are local
biholomorphisms, and any real chart structures and Tau Ceti homological orientations whose
fundamental classes restrict to `chartLocalClass` on the maximal analytic atlases, the degree-`k`
component of `finiteBorelComplexFibreIntegration` agrees with the Poincaré duality pushforward
built from those manifold structures and orientations. -/
theorem finiteBorelComplexFibreIntegration_comp_lof_eq
    {R : Type} [CommRing R]
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : e ≤ d)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e)
    (k : ℕ) (hk : 2 * (d - e) ≤ k)
    [hT2D : T2Space (borelApproximation D k)] [hCompD : CompactSpace (borelApproximation D k)]
    [hChartsD : ChartedSpace (Fin (d + k) → ℂ) (borelApproximation D k)]
    [hManD : IsManifold 𝓘(ℂ, Fin (d + k) → ℂ) ω (borelApproximation D k)]
    (hTrivD : ∀ i : Fin (k + 1),
      IsLocalDiffeomorph (N := borelApproximation D k)
        (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + k) → ℂ) ω
        (fun p : (Fin k → ℂ) × D =>
          let v : Fin (k + 1) → ℂ := i.insertNth 1 p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (k + 1) → ℂ // v ≠ 0})
            ⟨v, by
              intro hv
              have h := congrFun hv i
              simp [v] at h⟩ p.2 : borelApproximation D k)))
    [hT2Y : T2Space (borelApproximation Y k)] [hCompY : CompactSpace (borelApproximation Y k)]
    [hChartsY : ChartedSpace (Fin (e + k) → ℂ) (borelApproximation Y k)]
    [hManY : IsManifold 𝓘(ℂ, Fin (e + k) → ℂ) ω (borelApproximation Y k)]
    (hTrivY : ∀ i : Fin (k + 1),
      IsLocalDiffeomorph (N := borelApproximation Y k)
        (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin (e + k) → ℂ) ω
        (fun p : (Fin k → ℂ) × Y =>
          let v : Fin (k + 1) → ℂ := i.insertNth 1 p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (k + 1) → ℂ // v ≠ 0})
            ⟨v, by
              intro hv
              have h := congrFun hv i
              simp [v] at h⟩ p.2 : borelApproximation Y k)))
    [hRealD : ChartedSpace (Fin (2 * (d + k)) → ℝ) (borelApproximation D k)]
    (oD : TauCeti.HomologicalOrientation (borelApproximation D k)
      (Fin (2 * (d + k)) → ℝ) (2 * (d + k)))
    (hoD : ∀ (y : borelApproximation D k)
      (φ : OpenPartialHomeomorph (borelApproximation D k) (Fin (d + k) → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + k) → ℂ) ω (borelApproximation D k) →
      ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * (d + k))).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation D k)) (2 * (d + k))).hom
            (oD.fundamentalClass (Module.finrank_fin_fun ℝ))) =
          chartLocalClass (d + k) φ y hy)
    [hRealY : ChartedSpace (Fin (2 * (e + k)) → ℝ) (borelApproximation Y k)]
    (oY : TauCeti.HomologicalOrientation (borelApproximation Y k)
      (Fin (2 * (e + k)) → ℝ) (2 * (e + k)))
    (hoY : ∀ (y : borelApproximation Y k)
      (φ : OpenPartialHomeomorph (borelApproximation Y k) (Fin (e + k) → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (e + k) → ℂ) ω (borelApproximation Y k) →
      ∀ hy : y ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * (e + k))).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation Y k)) (2 * (e + k))).hom
            (oY.fundamentalClass (Module.finrank_fin_fun ℝ))) =
          chartLocalClass (e + k) φ y hy) :
    (finiteBorelComplexFibreIntegration d e hle f hf hD hY).comp
      (DirectSum.lof R ℕ (fun n => (borelCohomology (ModuleCat.of R R) D n : Type)) k) =
    (DirectSum.lof R ℕ (fun n => (borelCohomology (ModuleCat.of R R) Y n : Type))
        (k - 2 * (d - e))).comp
      ((borelStabilityEquiv (ModuleCat.of R R) Y (k - 2 * (d - e)) k
          (Nat.sub_le _ _)).toLinearMap.comp
        ((bettiOrientedGysinPushforward R (2 * (d + k)) (2 * (e + k))
          (borelApproximation D k) (borelApproximation Y k)
          oD oY (borelApproximationMap f hf k) k (k - 2 * (d - e))
          (by omega)).comp
          (borelStabilityEquiv (ModuleCat.of R R) D k k le_rfl).symm.toLinearMap)) := by
  -- Step 1: Any two complex stage manifold structures with holomorphic homogeneous-coordinate
  -- trivializations have the same maximal analytic atlas, hence any two orientations normalized
  -- by `chartLocalClass` on them have the same integral fundamental class.
  have hFundEq :
      ∀ {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
        (n : ℕ) [ChartedSpace (Fin n → ℂ) F]
        (hT2₁ hT2₂ : T2Space (borelApproximation F k))
        (hComp₁ hComp₂ : CompactSpace (borelApproximation F k))
        (c₁ c₂ : ChartedSpace (Fin (n + k) → ℂ) (borelApproximation F k))
        (_m₁ : letI := c₁; IsManifold 𝓘(ℂ, Fin (n + k) → ℂ) ω (borelApproximation F k))
        (_m₂ : letI := c₂; IsManifold 𝓘(ℂ, Fin (n + k) → ℂ) ω (borelApproximation F k))
        (_ht₁ : letI := c₁; ∀ i : Fin (k + 1),
          IsLocalDiffeomorph (N := borelApproximation F k)
            (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, Fin (n + k) → ℂ) ω
            (fun p : (Fin k → ℂ) × F =>
              let v : Fin (k + 1) → ℂ := i.insertNth 1 p.1
              (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (k + 1) → ℂ // v ≠ 0})
                ⟨v, by
                  intro hv
                  have h := congrFun hv i
                  simp [v] at h⟩ p.2 : borelApproximation F k)))
        (_ht₂ : letI := c₂; ∀ i : Fin (k + 1),
          IsLocalDiffeomorph (N := borelApproximation F k)
            (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, Fin (n + k) → ℂ) ω
            (fun p : (Fin k → ℂ) × F =>
              let v : Fin (k + 1) → ℂ := i.insertNth 1 p.1
              (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (k + 1) → ℂ // v ≠ 0})
                ⟨v, by
                  intro hv
                  have h := congrFun hv i
                  simp [v] at h⟩ p.2 : borelApproximation F k)))
        (r₁ r₂ : ChartedSpace (Fin (2 * (n + k)) → ℝ) (borelApproximation F k))
        (o₁ : letI := r₁; TauCeti.HomologicalOrientation (borelApproximation F k)
          (Fin (2 * (n + k)) → ℝ) (2 * (n + k)))
        (o₂ : letI := r₂; TauCeti.HomologicalOrientation (borelApproximation F k)
          (Fin (2 * (n + k)) → ℝ) (2 * (n + k)))
        (_ho₁ : letI := hT2₁; letI := hComp₁; letI := c₁; letI := r₁;
          ∀ (y : borelApproximation F k)
            (φ : OpenPartialHomeomorph (borelApproximation F k) (Fin (n + k) → ℂ)),
            φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n + k) → ℂ) ω (borelApproximation F k) →
            ∀ hy : y ∈ φ.source,
              (relativeHomologyProjection ℤ (pointComplementPair y) (2 * (n + k))).hom
                ((TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation F k))
                  (2 * (n + k))).hom
                  (o₁.fundamentalClass (Module.finrank_fin_fun ℝ))) =
                chartLocalClass (n + k) φ y hy)
        (_ho₂ : letI := hT2₂; letI := hComp₂; letI := c₂; letI := r₂;
          ∀ (y : borelApproximation F k)
            (φ : OpenPartialHomeomorph (borelApproximation F k) (Fin (n + k) → ℂ)),
            φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n + k) → ℂ) ω (borelApproximation F k) →
            ∀ hy : y ∈ φ.source,
              (relativeHomologyProjection ℤ (pointComplementPair y) (2 * (n + k))).hom
                ((TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation F k))
                  (2 * (n + k))).hom
                  (o₂.fundamentalClass (Module.finrank_fin_fun ℝ))) =
                chartLocalClass (n + k) φ y hy),
        (letI := hT2₁; letI := hComp₁; letI := r₁;
          o₁.fundamentalClass (Module.finrank_fin_fun ℝ)) =
        (letI := hT2₂; letI := hComp₂; letI := r₂;
          o₂.fundamentalClass (Module.finrank_fin_fun ℝ)) := by
    intro F _ _ _ n _ hT2₁ hT2₂ hComp₁ hComp₂ c₁ c₂ m₁ m₂ ht₁ ht₂ r₁ r₂ o₁ o₂ ho₁ ho₂
    obtain rfl := Subsingleton.elim hT2₁ hT2₂
    obtain rfl := Subsingleton.elim hComp₁ hComp₂
    let := hT2₁
    let := hComp₁
    let τ : Fin (k + 1) → (Fin k → ℂ) × F → borelApproximation F k := fun i p =>
      let v : Fin (k + 1) → ℂ := i.insertNth 1 p.1
      (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (k + 1) → ℂ // v ≠ 0})
        ⟨v, by
          intro hv
          have h := congrFun hv i
          simp [v] at h⟩ p.2 : borelApproximation F k)
    have hCover : ∀ y : borelApproximation F k,
        ∃ (i : Fin (k + 1)) (p : (Fin k → ℂ) × F), τ i p = y := by
      intro y
      refine TauCeti.BalancedProduct.ind ?_ y
      rintro ⟨v, hv⟩ x
      have hne : ∃ i : Fin (k + 1), v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      obtain ⟨i, hi⟩ := hne
      let u : ℂˣ := Units.mk0 (v i) hi
      let w : Fin k → ℂ := i.removeNth (u⁻¹ • v)
      refine ⟨i, (w, u⁻¹ • x), ?_⟩
      change TauCeti.BalancedProduct.mk ℂˣ
          (⟨i.insertNth 1 w, _⟩ : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) (u⁻¹ • x) =
        TauCeti.BalancedProduct.mk ℂˣ (⟨v, hv⟩ : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) x
      rw [TauCeti.BalancedProduct.mk_eq_mk_iff]
      refine ⟨u⁻¹, ?_, rfl⟩
      apply Subtype.ext
      have hvi : (u⁻¹ • v) i = 1 := by
        change (v i)⁻¹ * v i = 1
        exact inv_mul_cancel₀ hi
      change u⁻¹ • v = i.insertNth 1 (i.removeNth (u⁻¹ • v))
      simpa only [hvi] using (Fin.insertNth_self_removeNth i (u⁻¹ • v)).symm
    have hId : ∀ (ca cb : ChartedSpace (Fin (n + k) → ℂ) (borelApproximation F k)),
        (letI := ca; ∀ i : Fin (k + 1),
          IsLocalDiffeomorph (N := borelApproximation F k)
            (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, Fin (n + k) → ℂ) ω (τ i)) →
        (letI := cb; ∀ i : Fin (k + 1),
          IsLocalDiffeomorph (N := borelApproximation F k)
            (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, Fin (n + k) → ℂ) ω (τ i)) →
        @ContMDiff ℂ _ _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _ ca
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _ cb ω id := by
      intro ca cb hta htb y
      obtain ⟨i, p, rfl⟩ := hCover y
      clear c₁ c₂ m₁ m₂ ht₁ ht₂ ho₁ ho₂
      have hta_p := hta i p
      have htb_p := htb i p
      obtain ⟨invFun, hsymm, hinv_left, hinv_ev⟩ :
          ∃ invFun : borelApproximation F k → (Fin k → ℂ) × F,
            @ContMDiffAt ℂ _ _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ)
              (borelApproximation F k) _ ca
              _ _ _ _ _ (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) ((Fin k → ℂ) × F) _ _
              ω invFun (τ i p) ∧
            invFun (τ i p) = p ∧
            τ i ∘ invFun =ᶠ[nhds (τ i p)] id := by
        clear cb htb htb_p
        exact ⟨hta_p.localInverse.toPartialEquiv,
          hta_p.contMDiffAt_localInverse,
          hta_p.localInverse_left_inv hta_p.localInverse_mem_target,
          hta_p.localInverse_eventuallyEq_right⟩
      have hfwd : @ContMDiffAt ℂ _ _ _ _ _ _ (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
          ((Fin k → ℂ) × F) _ _
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _ cb
          ω (τ i) (invFun (τ i p)) := by
        rw [hinv_left]
        clear ca hta hta_p invFun hsymm hinv_left hinv_ev
        exact htb_p.contMDiffAt
      have hcomp := @ContMDiffAt.comp ℂ _
        _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _
        _ _ _ _ _ (𝓘(ℂ, Fin k → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) ((Fin k → ℂ) × F) _
        _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _
        ca _ cb invFun ω (τ i) (τ i p) hfwd hsymm
      exact @ContMDiffAt.congr_of_eventuallyEq ℂ _
        _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _ ca
        _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _ cb
        (τ i ∘ invFun) id (τ i p) ω hcomp hinv_ev.symm
    have hId12 := hId c₁ c₂ ht₁ ht₂
    have hId21 := hId c₂ c₁ ht₂ ht₁
    have hAtlas : ∀ φ : OpenPartialHomeomorph (borelApproximation F k) (Fin (n + k) → ℂ),
        (letI := c₁; φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n + k) → ℂ) ω
          (borelApproximation F k)) →
        (letI := c₂; φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n + k) → ℂ) ω
          (borelApproximation F k)) := by
      intro φ hφ
      rw [letI := c₂; letI := m₂; IsManifold.mem_maximalAtlas_iff_contMDiffOn]
      refine ⟨?_, ?_⟩
      · have h1 := letI := c₁; contMDiffOn_of_mem_maximalAtlas hφ
        have hId21_on := @ContMDiff.contMDiffOn ℂ _
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _ c₂
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _ c₁
          id φ.source ω hId21
        exact @ContMDiffOn.comp ℂ _
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (Fin (n + k) → ℂ) _
          c₂ c₁ _ id φ.source ω φ.source φ h1 hId21_on (fun _ hx => hx)
      · have h2 := letI := c₁; contMDiffOn_symm_of_mem_maximalAtlas hφ
        exact @ContMDiff.comp_contMDiffOn ℂ _
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (Fin (n + k) → ℂ) _
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _
          _ _ _ _ _ 𝓘(ℂ, Fin (n + k) → ℂ) (borelApproximation F k) _
          _ c₁ c₂ ω φ.symm id φ.target hId12 h2
    -- Now compare fundamental classes via local homology uniqueness on the compact manifold.
    let a := TauCeti.uliftIntHomologyIso (TopCat.of (borelApproximation F k)) (2 * (n + k))
    refine a.toLinearEquiv.injective ?_
    let γ₁ := a.hom (letI := r₁; o₁.fundamentalClass (Module.finrank_fin_fun ℝ))
    let γ₂ := a.hom (letI := r₂; o₂.fundamentalClass (Module.finrank_fin_fun ℝ))
    change γ₁ = γ₂
    let S := ModuleCat.of ℤ ℤ
    refine (TauCeti.singularHomologyπ_compl_univ_bijective
      (M := borelApproximation F k) S (2 * (n + k))).injective ?_
    let := r₁
    refine TauCeti.localHomology_ext_of_isCompact S (E := Fin (2 * (n + k)) → ℝ)
      (n := 2 * (n + k)) (Module.finrank_fin_fun ℝ) isCompact_univ fun y hy => ?_
    have hpt : (relativeHomologyProjection ℤ (pointComplementPair y) (2 * (n + k))).hom γ₁ =
        (relativeHomologyProjection ℤ (pointComplementPair y) (2 * (n + k))).hom γ₂ := by
      let φ := letI := c₁; chartAt (Fin (n + k) → ℂ) y
      have hyφ : y ∈ φ.source := letI := c₁; mem_chart_source (Fin (n + k) → ℂ) y
      have hφ1 : letI := c₁; φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n + k) → ℂ) ω
          (borelApproximation F k) :=
        letI := c₁; letI := m₁; IsManifold.chart_mem_maximalAtlas y
      have hφ2 := hAtlas φ hφ1
      exact (ho₁ y φ hφ1 hyφ).trans (ho₂ y φ hφ2 hyφ).symm
    have hres : ∀ γ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (borelApproximation F k))
        (2 * (n + k)),
        TauCeti.localHomologyRestriction S (Set.singleton_subset_iff.2 hy) (2 * (n + k))
          (((TopPair.ofSubset ((Set.univ : Set (TopCat.of (borelApproximation F k)))ᶜ)).singularHomologyπ
            S (2 * (n + k))).hom γ) =
        (relativeHomologyTauCetiIso ℤ (pointComplementPair y) (2 * (n + k))).hom
          ((relativeHomologyProjection ℤ (pointComplementPair y) (2 * (n + k))).hom γ) := by
      intro γ
      have h1 := TauCeti.singularHomologyToLocalHomology_apply S y γ
      have h2 := TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ S y γ
      have h3 := ConcreteCategory.congr_hom
        (relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℤ
          (pointComplementPair y) (2 * (n + k))) γ
      exact (h1.symm.trans h2).trans h3.symm
    rw [hres γ₁, hres γ₂, hpt]
  -- Step 2: Equal integral fundamental classes yield equal `bettiOrientedGysinPushforward`.
  have hPushEq :
      ∀ {nD nX : ℕ} {MD MX : Type} [TopologicalSpace MD] [TopologicalSpace MX]
        (hT2D₁ hT2D₂ : T2Space MD) (hCompD₁ hCompD₂ : CompactSpace MD)
        (hT2X₁ hT2X₂ : T2Space MX) (hCompX₁ hCompX₂ : CompactSpace MX)
        (rD₁ rD₂ : ChartedSpace (Fin nD → ℝ) MD)
        (rX₁ rX₂ : ChartedSpace (Fin nX → ℝ) MX)
        (oD₁ : letI := rD₁; TauCeti.HomologicalOrientation MD (Fin nD → ℝ) nD)
        (oD₂ : letI := rD₂; TauCeti.HomologicalOrientation MD (Fin nD → ℝ) nD)
        (oX₁ : letI := rX₁; TauCeti.HomologicalOrientation MX (Fin nX → ℝ) nX)
        (oX₂ : letI := rX₂; TauCeti.HomologicalOrientation MX (Fin nX → ℝ) nX)
        (j : TopCat.of MD ⟶ TopCat.of MX) (m t : ℕ) (hshift : m + nX = t + nD),
        (letI := hT2D₁; letI := hCompD₁; letI := rD₁;
          oD₁.fundamentalClass (Module.finrank_fin_fun ℝ)) =
        (letI := hT2D₂; letI := hCompD₂; letI := rD₂;
          oD₂.fundamentalClass (Module.finrank_fin_fun ℝ)) →
        (letI := hT2X₁; letI := hCompX₁; letI := rX₁;
          oX₁.fundamentalClass (Module.finrank_fin_fun ℝ)) =
        (letI := hT2X₂; letI := hCompX₂; letI := rX₂;
          oX₂.fundamentalClass (Module.finrank_fin_fun ℝ)) →
        (letI := hT2D₁; letI := hCompD₁; letI := rD₁;
          letI := hT2X₁; letI := hCompX₁; letI := rX₁;
          bettiOrientedGysinPushforward R nD nX MD MX oD₁ oX₁ j m t hshift) =
        (letI := hT2D₂; letI := hCompD₂; letI := rD₂;
          letI := hT2X₂; letI := hCompX₂; letI := rX₂;
          bettiOrientedGysinPushforward R nD nX MD MX oD₂ oX₂ j m t hshift) := by
    intro nD nX MD MX _ _ hT2D₁ hT2D₂ hCompD₁ hCompD₂ hT2X₁ hT2X₂ hCompX₁ hCompX₂
      rD₁ rD₂ rX₁ rX₂ oD₁ oD₂ oX₁ oX₂ j m t hshift hfundD hfundX
    obtain rfl := Subsingleton.elim hT2D₁ hT2D₂
    obtain rfl := Subsingleton.elim hCompD₁ hCompD₂
    obtain rfl := Subsingleton.elim hT2X₁ hT2X₂
    obtain rfl := Subsingleton.elim hCompX₁ hCompX₂
    let := hT2D₁
    let := hCompD₁
    let := hT2X₁
    let := hCompX₁
    have hcoeffD : (letI := rD₁; coefficientFundamentalClass R nD MD oD₁) =
        (letI := rD₂; coefficientFundamentalClass R nD MD oD₂) := by
      simp only [coefficientFundamentalClass,
        TauCeti.HomologicalOrientation.fundamentalClassOver_def]
      exact congrArg _ hfundD
    have hcoeffX : (letI := rX₁; coefficientFundamentalClass R nX MX oX₁) =
        (letI := rX₂; coefficientFundamentalClass R nX MX oX₂) := by
      simp only [coefficientFundamentalClass,
        TauCeti.HomologicalOrientation.fundamentalClassOver_def]
      exact congrArg _ hfundX
    have hcapD : ∀ (p q : ℕ) (h : p + q = nD),
        (letI := rD₁; capFundamentalClass R nD MD oD₁ p q h) =
        (letI := rD₂; capFundamentalClass R nD MD oD₂ p q h) := fun p q h => by
      simp only [capFundamentalClass, hcoeffD]
    have hcapX : ∀ (p q : ℕ) (h : p + q = nX),
        (letI := rX₁; capFundamentalClass R nX MX oX₁ p q h) =
        (letI := rX₂; capFundamentalClass R nX MX oX₂ p q h) := fun p q h => by
      simp only [capFundamentalClass, hcoeffX]
    have hNat : ∀ (m' t' : ℕ) (hshift' : m' + nX = t' + nD),
        (letI := rD₁; letI := rX₁;
          complexOrientedGysinPushforwardNat R nD nX MD MX oD₁ oX₁ j m' t' hshift') =
        (letI := rD₂; letI := rX₂;
          complexOrientedGysinPushforwardNat R nD nX MD MX oD₂ oX₂ j m' t' hshift') := by
      intro m' t' hshift'
      unfold complexOrientedGysinPushforwardNat
      split_ifs with hm'
      · ext α
        simp only [LinearMap.comp_apply]
        have heq_cap := hcapX t' (nD - m') (by omega)
        have hbij₁ := letI := rX₁; capFundamentalClass_bijective R nX MX oX₁ t' (nD - m') (by omega)
        have hbij₂ := letI := rX₂; capFundamentalClass_bijective R nX MX oX₂ t' (nD - m') (by omega)
        apply hbij₁.1
        change (LinearEquiv.ofBijective _ hbij₁)
            ((LinearEquiv.ofBijective _ hbij₁).symm _) =
          (letI := rX₁; capFundamentalClass R nX MX oX₁ t' (nD - m') (by omega))
            ((LinearEquiv.ofBijective _ hbij₂).symm _)
        rw [LinearEquiv.apply_symm_apply, heq_cap]
        change _ = (LinearEquiv.ofBijective _ hbij₂) ((LinearEquiv.ofBijective _ hbij₂).symm _)
        rw [LinearEquiv.apply_symm_apply, hcapD]
      · rfl
    have hGysin : (letI := rD₁; letI := rX₁;
          complexOrientedGysinPushforward R nD nX MD MX oD₁ oX₁ j (m : ℤ)) =
        (letI := rD₂; letI := rX₂;
          complexOrientedGysinPushforward R nD nX MD MX oD₂ oX₂ j (m : ℤ)) := by
      unfold complexOrientedGysinPushforward
      split_ifs
      · simp only [hNat]
      · rfl
    unfold bettiOrientedGysinPushforward
    simp only [hGysin]
  -- Step 3: Unfold `finiteBorelComplexFibreIntegration` at degree `k` and apply Steps 1 and 2.
  ext x
  simp only [LinearMap.comp_apply, finiteBorelComplexFibreIntegration, DirectSum.toModule_lof,
    dite_eq_left hk]
  have hfundD := hFundEq d (hD k).choose hT2D (hD k).choose_spec.choose hCompD
    (hD k).choose_spec.choose_spec.choose hChartsD
    (hD k).choose_spec.choose_spec.choose_spec.1 hManD
    (hD k).choose_spec.choose_spec.choose_spec.2 hTrivD
    (letI := (hD k).choose; letI := (hD k).choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose_spec.1;
      complexChartRealCharts (d + k) (borelApproximation D k)) hRealD
    (letI := (hD k).choose; letI := (hD k).choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose_spec.1;
      complexChartTauOrientationData (d + k) (borelApproximation D k)) oD
    (letI := (hD k).choose; letI := (hD k).choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose_spec.1;
      complexChartTauOrientationData_spec (d + k) (borelApproximation D k)) hoD
  have hfundY := hFundEq e (hY k).choose hT2Y (hY k).choose_spec.choose hCompY
    (hY k).choose_spec.choose_spec.choose hChartsY
    (hY k).choose_spec.choose_spec.choose_spec.1 hManY
    (hY k).choose_spec.choose_spec.choose_spec.2 hTrivY
    (letI := (hY k).choose; letI := (hY k).choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose_spec.1;
      complexChartRealCharts (e + k) (borelApproximation Y k)) hRealY
    (letI := (hY k).choose; letI := (hY k).choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose_spec.1;
      complexChartTauOrientationData (e + k) (borelApproximation Y k)) oY
    (letI := (hY k).choose; letI := (hY k).choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose_spec.1;
      complexChartTauOrientationData_spec (e + k) (borelApproximation Y k)) hoY
  have hpush := hPushEq (hD k).choose hT2D (hD k).choose_spec.choose hCompD
    (hY k).choose hT2Y (hY k).choose_spec.choose hCompY
    (letI := (hD k).choose; letI := (hD k).choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose_spec.1;
      complexChartRealCharts (d + k) (borelApproximation D k)) hRealD
    (letI := (hY k).choose; letI := (hY k).choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose_spec.1;
      complexChartRealCharts (e + k) (borelApproximation Y k)) hRealY
    (letI := (hD k).choose; letI := (hD k).choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose;
      letI := (hD k).choose_spec.choose_spec.choose_spec.1;
      complexChartTauOrientationData (d + k) (borelApproximation D k)) oD
    (letI := (hY k).choose; letI := (hY k).choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose;
      letI := (hY k).choose_spec.choose_spec.choose_spec.1;
      complexChartTauOrientationData (e + k) (borelApproximation Y k)) oY
    (borelApproximationMap f hf k) k (k - 2 * (d - e)) (by omega) hfundD hfundY
  rw [hpush]

end HodgeAtoms
