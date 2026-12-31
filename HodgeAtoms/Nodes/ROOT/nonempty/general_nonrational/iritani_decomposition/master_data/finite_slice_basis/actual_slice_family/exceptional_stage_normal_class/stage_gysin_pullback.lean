module

public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_pullback_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_gysin

/-!
# The class of an invariant divisor cut out by a section of a pulled back line bundle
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

/-- The derivative of a composite with a map whose derivative is surjective is nonzero if that of
the outer function is. -/
private theorem mfderiv_comp_ne_zero {m m' : ℕ} {W W' : Type} [TopologicalSpace W]
    [ChartedSpace (Fin m → ℂ) W] [TopologicalSpace W'] [ChartedSpace (Fin m' → ℂ) W']
    {φ : W → W'} {g : W' → ℂ} {z : W}
    (hg : MDifferentiableAt 𝓘(ℂ, Fin m' → ℂ) 𝓘(ℂ) g (φ z))
    (hφ : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m' → ℂ) φ z)
    (hs : Function.Surjective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m' → ℂ) φ z))
    (h : mfderiv 𝓘(ℂ, Fin m' → ℂ) 𝓘(ℂ) g (φ z) ≠ 0) :
    mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (fun w ↦ g (φ w)) z ≠ 0 := by
  intro h0
  apply h
  have hcomp := mfderiv_comp z hg hφ
  ext v
  obtain ⟨u, rfl⟩ := hs v
  exact (DFunLike.congr_fun hcomp u).symm.trans (DFunLike.congr_fun h0 u)

variable {D W W' : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
  [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
  [TopologicalSpace W'] [MulAction ℂˣ W'] [ContinuousSMul ℂˣ W']
  (f : C(D, W)) (hf : ∀ (t : ℂˣ) (y : D), f (t • y) = t • f y)
  (φ : C(W, W')) (hφ : ∀ (t : ℂˣ) (y : W), φ (t • y) = t • φ y)
  (L : W' → Type) [addL : ∀ y, AddCommGroup (L y)] [moduleL : ∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : W'), L y →L[ℂ] L (t • y))
  (h₁ : ∀ (y : W') (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : W') (v : L y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))

/-- **The normal class of an invariant divisor, for a section of a pulled back line bundle.** This
is `stage_gysin_one_restriction` when the line bundle and its invariant section are pulled back
along an equivariant holomorphic map `φ : W → W'` with surjective derivative. -/
theorem stage_gysin_one_restriction_comp {m m' c s : ℕ} (hs : 2 ≤ s)
    [ChartedSpace (Fin m → ℂ) W] [ChartedSpace (Fin m' → ℂ) W']
    [T2Space (borelApproximation D s)] [CompactSpace (borelApproximation D s)]
    [T2Space (borelApproximation W s)] [CompactSpace (borelApproximation W s)]
    [ChartedSpace (Fin c → ℂ) (borelApproximation D s)]
    [ChartedSpace (Fin (c + 1) → ℂ) (borelApproximation W s)]
    [IsManifold 𝓘(ℂ, Fin c → ℂ) ω (borelApproximation D s)]
    [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) ω (borelApproximation W s)]
    (hφd : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m' → ℂ) ω φ)
    (hφs : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m' → ℂ) φ y))
    (σ : ∀ y, L y) (hinv : ∀ (t : ℂˣ) (y : W'), ρ t y (σ y) = σ (t • y))
    (hzero : ∀ y, σ (φ y) = 0 ↔ y ∈ range f)
    (hhol : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin m' → ℂ) 𝓘(ℂ) ω
      (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet)
    (hreg : ∀ y₀, ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
      mfderiv 𝓘(ℂ, Fin m' → ℂ) 𝓘(ℂ) (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0)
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
        ((borelRestriction (ModuleCat.of ℂ ℂ) (φ.comp f)
            (fun t y ↦ by simp [hf, hφ]) 2).hom
          (equivariantFirstChernClass W' L ρ h₁ hₘ hc)) := by
  obtain ⟨ρP, hHEq, hP₁, hPₘ, hPc⟩ := equivariantPullbackAction φ hφ L ρ h₁ hₘ hc
  let _ (y : W) : AddCommGroup (((⇑φ) *ᵖ L) y) := addL (φ y)
  let _ (y : W) : Module ℂ (((⇑φ) *ᵖ L) y) := moduleL (φ y)
  let _ : VectorBundle ℂ ℂ ((⇑φ) *ᵖ L) := VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) φ
  have hinvP (t : ℂˣ) (y : W) : ρP t y (σ (φ y)) = σ (φ (t • y)) := by
    have h : ∀ {z z' : W'}, z = z' → HEq (σ z) (σ z') := fun h ↦ h ▸ HEq.rfl
    exact eq_of_heq ((hHEq t y (σ (φ y))).trans
      ((heq_of_eq (hinv t (φ y))).trans (h (hφ t y).symm)))
  have hE := borelAssociatedPullbackEuler φ hφ L ρ h₁ hₘ hc ρP hHEq hP₁ hPₘ hPc
  have hC := ConcreteCategory.congr_hom
    (borelRestriction_comp (ModuleCat.of ℂ ℂ) φ hφ f hf 2)
    (equivariantFirstChernClass W' L ρ h₁ hₘ hc)
  refine (@stage_gysin_one_restriction D W _ _ _ _ _ _ f hf ((⇑φ) *ᵖ L) (fun y ↦ addL (φ y))
    (fun y ↦ moduleL (φ y)) _ _ _ (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) φ) ρP hP₁
    hPₘ hPc m c s hs _ _ _ _ _ _ _ _ _ (fun y ↦ σ (φ y)) hinvP hzero (fun y₀ ↦ ?_)
    (fun y₀ z hz h0 ↦ ?_) haff hemb).trans ?_
  · exact (hhol (φ y₀)).comp hφd.contMDiffOn (fun z hz ↦ hz)
  · have hd : MDifferentiableAt 𝓘(ℂ, Fin m' → ℂ) 𝓘(ℂ)
        (fun w ↦ (trivializationAt ℂ L (φ y₀) ⟨w, σ w⟩).2) (φ z) :=
      ((hhol (φ y₀)).contMDiffAt
        ((trivializationAt ℂ L (φ y₀)).open_baseSet.mem_nhds hz)).mdifferentiableAt (by simp)
    have hk := mfderiv_comp_ne_zero hd (hφd.mdifferentiable (by simp) z) (hφs z)
      (hreg (φ y₀) (φ z) hz h0)
    exact hk
  · refine congrArg (borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 s hs).symm ?_
    exact (congrArg (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom hE).symm.trans hC.symm

/-- **Coordinates of a holomorphic section.** Let `L` be a holomorphic line bundle on a complex
manifold and `σ` a holomorphic section whose coordinate in the preferred trivialization at each zero
has nonzero derivative there. Then the coordinate of `σ` in every preferred trivialization is
holomorphic with nonzero derivative at each zero. -/
theorem section_coordinates_regular {m : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] (L : M → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin m → ℂ)] (σ : ∀ y, L y)
    (hσ : ContMDiff 𝓘(ℂ, Fin m → ℂ) (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ)) ω
      fun x ↦ TotalSpace.mk' ℂ x (σ x))
    (hreg : ∀ x, σ x = 0 → mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L x ⟨y, σ y⟩).2) x ≠ 0) (y₀ : M) :
    ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω
      (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet ∧
    ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
      mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0 := by
  let e₀ := trivializationAt ℂ L y₀
  have hcont : ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω (fun z ↦ (e₀ ⟨z, σ z⟩).2) e₀.baseSet :=
    (e₀.contMDiffOn_section_iff e₀.open_baseSet subset_rfl).1 hσ.contMDiffOn
  refine ⟨hcont, fun z hz h0 hd ↦ hreg z h0 ?_⟩
  let e := trivializationAt ℂ L z
  have hze : z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ L z
  let u : M → ℂ := fun y ↦ (e₀ ⟨y, σ y⟩).2
  let a : M → ℂ := fun y ↦ (e₀.coordChangeL ℂ e y : ℂ →L[ℂ] ℂ) 1
  have hopen : IsOpen (e₀.baseSet ∩ e.baseSet) := e₀.open_baseSet.inter e.open_baseSet
  have ha : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) a z :=
    (((contMDiffOn_coordChangeL (n := ω) (IB := 𝓘(ℂ, Fin m → ℂ)) e₀ e).clm_apply
      contMDiffOn_const).contMDiffAt (hopen.mem_nhds ⟨hz, hze⟩)).mdifferentiableAt (by simp)
  have hu : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) u z :=
    (hcont.contMDiffAt (e₀.open_baseSet.mem_nhds hz)).mdifferentiableAt (by simp)
  have hu0 : u z = 0 := by
    show (e₀ ⟨z, σ z⟩).2 = 0
    rw [h0]
    exact congrArg Prod.snd (e₀.zeroSection ℂ hz)
  have hev : (fun y ↦ (e ⟨y, σ y⟩).2) =ᶠ[nhds z] u * a := by
    filter_upwards [hopen.mem_nhds ⟨hz, hze⟩] with y hy
    have h1 : (e₀.coordChangeL ℂ e y : ℂ →L[ℂ] ℂ) (u y) = (e ⟨y, σ y⟩).2 := by
      refine (e₀.coordChangeL_apply e hy (u y)).trans ?_
      have h2 : e₀.symm y (e₀ ⟨y, σ y⟩).2 = σ y := e₀.symm_apply_apply_mk hy.1 (σ y)
      exact congrArg (fun v ↦ (e ⟨y, v⟩).2) h2
    rw [← h1]
    show (e₀.coordChangeL ℂ e y : ℂ →L[ℂ] ℂ) (u y) = u y * a y
    conv_lhs => rw [← mul_one (u y), ← smul_eq_mul, map_smul]
    rfl
  have hprod := hu.hasMFDerivAt.mul ha.hasMFDerivAt
  have hd' : mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) u z = 0 := hd
  refine hev.mfderiv_eq.trans (hprod.mfderiv.trans ?_)
  rw [hd', hu0]
  exact (congrArg₂ (· + ·) (zero_smul ℂ _) (smul_zero (a z))).trans (add_zero _)

end HodgeAtoms
