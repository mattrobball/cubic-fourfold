module

public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.zero_set_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.holomorphic_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_chern_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_coordinates
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# The class of an invariant divisor on a finite Borel stage
-/

public section

open CategoryTheory Bundle Set Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- `gysin_one_eq_firstChernClass_of_section` for the sealed orientations of compact complex
manifolds. -/
private theorem gysin_one_eq_firstChernClass_of_section_data (c : ℕ) (N X : Type)
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (Fin c → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin c → ℂ) ω N]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin (c + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) ω X]
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin (c + 1) → ℂ)]
    (f : C(N, X)) (hf : IsSmoothEmbedding 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin (c + 1) → ℂ) ω f)
    (s : ∀ x, L x)
    (hs : ContMDiff 𝓘(ℂ, Fin (c + 1) → ℂ) (𝓘(ℂ, Fin (c + 1) → ℂ).prod 𝓘(ℂ)) ω
      fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hzero : ∀ x, s x = 0 ↔ x ∈ range f)
    (hreg : ∀ x, s x = 0 → mfderiv 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x ≠ 0) :
    letI := complexChartRealCharts c N
    letI := complexChartRealCharts (c + 1) X
    bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) N X
        (complexChartTauOrientationData c N) (complexChartTauOrientationData (c + 1) X)
        (TopCat.ofHom f) 0 2 (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of N)) =
      complexIntegralClass (TopCat.of X) 2 (integralFirstChernClass (c + 1) X L) := by
  have : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L
  have h := gysin_one_eq_firstChernClass_of_section c N X L f hf s hs hzero hreg
  have key : ∀ (RN : ChartedSpace (Fin (2 * c) → ℝ) N) (RX : ChartedSpace (Fin (2 * (c + 1)) → ℝ) X)
      (oN : TauCeti.HomologicalOrientation N (Fin (2 * c) → ℝ) (2 * c))
      (oX : TauCeti.HomologicalOrientation X (Fin (2 * (c + 1)) → ℝ) (2 * (c + 1))),
      RN = (complexChartTauOrientation c N).choose →
      RX = (complexChartTauOrientation (c + 1) X).choose →
      HEq oN (complexChartTauOrientation c N).choose_spec.choose →
      HEq oX (complexChartTauOrientation (c + 1) X).choose_spec.choose →
      bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) N X oN oX
        (TopCat.ofHom f) 0 2 (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of N)) =
      complexIntegralClass (TopCat.of X) 2 (integralFirstChernClass (c + 1) X L) := by
    rintro _ _ oN oX rfl rfl hN hX
    obtain rfl := eq_of_heq hN
    obtain rfl := eq_of_heq hX
    exact h
  exact key _ _ _ _ (complexChartRealCharts_eq_choose c N)
    (complexChartRealCharts_eq_choose (c + 1) X) (complexChartTauOrientationData_heq_choose c N)
    (complexChartTauOrientationData_heq_choose (c + 1) X)

/-- The maps of Borel stages induced by an equivariant map commute with the inclusions of
stages. -/
private theorem finiteModelInclusion_comp_borelApproximationMap {D W : Type} [TopologicalSpace D]
    [MulAction ℂˣ D] [ContinuousSMul ℂˣ D] [TopologicalSpace W] [MulAction ℂˣ W]
    [ContinuousSMul ℂˣ W] (f : C(D, W)) (hf : ∀ (t : ℂˣ) (y : D), f (t • y) = t • f y)
    (k s : ℕ) (hs : k ≤ s) :
    finiteModelInclusion D k s hs ≫ borelApproximationMap f hf s =
      borelApproximationMap f hf k ≫ finiteModelInclusion W k s hs := by
  ext q
  induction q using TauCeti.BalancedProduct.ind with
  | _ e y =>
    show borelApproximationMap f hf s (finiteModelInclusion D k s hs
        (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelInclusion W k s hs (borelApproximationMap f hf k (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelInclusion_mk]

variable {D W : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
  [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
  (f : C(D, W)) (hf : ∀ (t : ℂˣ) (y : D), f (t • y) = t • f y)
  (L : W → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : W), L y →L[ℂ] L (t • y))
  (h₁ : ∀ (y : W) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : W) (v : L y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))

/-- **The normal class of an invariant divisor on a finite Borel stage.** Let `f : D → W` be an
equivariant map whose image is the zero set of an invariant section of an equivariant line bundle
`L`, holomorphic in the preferred trivializations with nonzero derivative at each zero. Suppose the
stages `E_s ×_T D` and `E_s ×_T W`, `s ≥ 2`, are compact complex manifolds, that the affine sections
of the second are local isomorphisms and that `f` induces a holomorphic embedding of the first in
the second. Then the restriction of the Gysin image of `1` to `E_s ×_T D` represents the
restriction to `D` of the equivariant first Chern class of `L`. -/
theorem stage_gysin_one_restriction {m c s : ℕ} (hs : 2 ≤ s) [ChartedSpace (Fin m → ℂ) W]
    [T2Space (borelApproximation D s)] [CompactSpace (borelApproximation D s)]
    [T2Space (borelApproximation W s)] [CompactSpace (borelApproximation W s)]
    [ChartedSpace (Fin c → ℂ) (borelApproximation D s)]
    [ChartedSpace (Fin (c + 1) → ℂ) (borelApproximation W s)]
    [IsManifold 𝓘(ℂ, Fin c → ℂ) ω (borelApproximation D s)]
    [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) ω (borelApproximation W s)]
    (σ : ∀ y, L y) (hinv : ∀ (t : ℂˣ) (y : W), ρ t y (σ y) = σ (t • y))
    (hzero : ∀ y, σ y = 0 ↔ y ∈ range f)
    (hhol : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω
      (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet)
    (hreg : ∀ y₀, ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
      mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0)
    (haff : ∀ i : Fin (s + 1), IsLocalDiffeomorph (N := borelApproximation W s)
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) 𝓘(ℂ, Fin (c + 1) → ℂ) ω (affineSection W s i))
    (hemb : IsSmoothEmbedding 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin (c + 1) → ℂ) ω
      (borelApproximationMap f hf s)) :
    letI := complexChartRealCharts c (borelApproximation D s)
    letI := complexChartRealCharts (c + 1) (borelApproximation W s)
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap f hf s) 2).hom
      (bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) _ _
        (complexChartTauOrientationData c (borelApproximation D s))
        (complexChartTauOrientationData (c + 1) (borelApproximation W s))
        (borelApproximationMap f hf s) 0 2 (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ) (borelApproximation D s))) =
      (borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 s hs).symm
        ((borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom
          (equivariantFirstChernClass W L ρ h₁ hₘ hc)) := by
  have : SecondCountableTopology (borelApproximation W s) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (c + 1) → ℂ) (borelApproximation W s)
  let Z := borelAssociatedLineBundle W L ρ h₁ hₘ hc s
  obtain ⟨κ, hκ, hκc, hκr, hκ0⟩ := exists_stage_coordinates L ρ h₁ hₘ hc s σ hinv hhol hreg haff
  have hZ : Z.IsContMDiff 𝓘(ℂ, Fin (c + 1) → ℂ) ω :=
    isContMDiff_of_section_coordinates Z κ hκ hκc hκr
  obtain ⟨τ, hτ, hτ0, hτr⟩ := exists_section_of_coordinates Z κ hκ hκc hκr
  have hrange (q : borelApproximation W s) : τ q = 0 ↔ q ∈ range (borelApproximationMap f hf s) := by
    induction q using TauCeti.BalancedProduct.ind with
    | _ e y =>
      refine (hτ0 _ _ (Z.mem_baseSet_at _)).trans ((hκ0 _ e y (Z.mem_baseSet_at _)).trans
        ((hzero y).trans ⟨?_, ?_⟩))
      · rintro ⟨x, rfl⟩
        exact ⟨(TauCeti.BalancedProduct.mk ℂˣ e x : borelApproximation D s),
          borelApproximationMap_mk f hf s e x⟩
      · rintro ⟨q', hq'⟩
        induction q' using TauCeti.BalancedProduct.ind with
        | _ e' x =>
          have h := (borelApproximationMap_mk f hf s e' x).symm.trans hq'
          obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
          have h2 : t • y = f x := congrArg Prod.snd ht
          refine ⟨t⁻¹ • x, ?_⟩
          rw [hf, ← h2, inv_smul_smul]
  have h := gysin_one_eq_firstChernClass_of_section_data c (borelApproximation D s)
    (borelApproximation W s) Z.Fiber (borelApproximationMap f hf s).hom hemb τ hτ hrange hτr
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  rw [borelStabilityEquiv_apply]
  refine (congrArg (fun z ↦ (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion D 2 s hs) 2).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap f hf s) 2).hom z)) h).trans ?_
  have h3 : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap f hf s) 2 ≫
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion D 2 s hs) 2 =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion W 2 s hs) 2 ≫
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap f hf 2) 2 := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp,
      finiteModelInclusion_comp_borelApproximationMap]
  refine (ConcreteCategory.congr_hom h3 _).trans ?_
  exact congrArg (fun z ↦ (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom z)
    (singularCohomologyMap_stage_firstChernClass L ρ h₁ hₘ hc s hs)

end HodgeAtoms
