module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.Topology.Sets.Opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_pos.primitive22_weil_identity
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra.fibre_wedge_eq_paired_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.primitive_integral_negative
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Geometry.Manifold.Complex.Orientation
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry Bundle
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- The pointwise Weil identity for a primitive real (2,2) form in the complex orientation. -/
private theorem primitive22_pointwise
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SecondCountableTopology M]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))
    (α : (HodgeAtoms.closedForms E M).1 (2 + 2))
    (hαtype : HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2) α.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 2 2)
    (hreal : ∀ (y : M) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, E) y), (α.1.1 y u).im = 0)
    (hprim0 : (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 2 (2 + 2)
        ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 = 0)
    (hE : Module.finrank ℂ E = 4) :
    letI : Bundle.RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
      hσ.compatible.riemannianBundle
    ∀ (y : M) (v : Fin (2 * Module.finrank ℂ E) → TangentSpace 𝓘(ℝ, E) y),
      Complex.reCLM.compContinuousAlternatingMap
          (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 (2 + 2) (2 + 2) α.1 α.1).1 y)
        (v ∘ Fin.cast (show (2 + 2) + (2 + 2) = 2 * Module.finrank ℂ E from by rw [hE]))
        = (24 : ℝ)⁻¹
          * TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 4
            ((TauCeti.SmoothForm.mapCoeff Complex.reCLM
              (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2) α.1)).val y)
            ((TauCeti.SmoothForm.mapCoeff Complex.reCLM
              (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2) α.1)).val y)
          * (ContinuousAlternatingMap.wedgePow (σ.val y) (Module.finrank ℂ E)) v := by
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2)
  let φ := e α.1
  let a := TauCeti.SmoothForm.mapCoeff Complex.reCLM φ
  have hr : ∀ (y : M)
      (v : Fin (2 + 2) → TangentSpace 𝓘(ℝ, E) y), (φ.val y v).im = 0 := by
    intro y v
    have hv : φ.val = α.1.val :=
      HodgeAtoms.smoothKFormsToSmoothFormEquiv_val (M)
        (2 + 2) α.1
    rw [hv]
    exact hreal y v
  have hax : ∀ y, a.val y = Complex.reCLM.compContinuousAlternatingMap (φ.val y) := by
    intro y
    apply ContinuousAlternatingMap.ext
    intro w
    dsimp only [a]
    rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
    exact Eq.refl _
  have hφreal : ∀ y, φ.val y = Complex.ofRealCLM.compContinuousAlternatingMap (a.val y) := by
    intro y
    apply ContinuousAlternatingMap.ext
    intro w
    rw [hax y]
    apply Complex.ext
    · simp
    · simp [hr y w]
  let hJ := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (E)
    (M)
  have hd : ∀ y, (hJ.toEndomorphism y).alternatingDerivation (φ.val y) = 0 := by
    intro y
    have h := ((hJ.mem_typeForms 2 2 φ).mp hαtype).apply y
    rw [h.alternatingDerivation_eq, sub_self, zero_mul, zero_smul]
  have hΘarg : ∀ (y : M)
      (v : Fin (2 + 2) → TangentSpace 𝓘(ℝ, E) y),
      ∑ i, a.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i))) = 0 := by
    intro y v
    have hΘφ := ContinuousLinearMap.alternatingDerivation_apply (hJ.toEndomorphism y)
      (φ.val y) v
    rw [hd y] at hΘφ
    have h2 : (∑ i, φ.val y (Function.update v i ((hJ.toEndomorphism y) (v i)))) = 0 := by
      simpa using hΘφ.symm
    have h1 : ∀ i, a.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i)))
        = Complex.reCLM (φ.val y (Function.update v i ((hJ.toEndomorphism y) (v i)))) := by
      intro i
      rw [hax y, TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← map_sum Complex.reCLM, h2]
    simp
  have hσfib : ∀ y,
      ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E)
          (M) 2).symm
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)).1 y
        = Complex.ofRealCLM.compContinuousAlternatingMap (σ.val y) := by
    intro y
    have h1 : ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E)
          (M) 2).symm
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)).1
        = (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ).val := by
      have hv := HodgeAtoms.smoothKFormsToSmoothFormEquiv_val
        (M) 2
        ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E)
          (M) 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ))
      rwa [LinearEquiv.apply_symm_apply] at hv
    rw [h1]
    apply ContinuousAlternatingMap.ext
    intro w
    rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
    rfl
  have hαfib : ∀ y, α.1.1 y = φ.val y := by
    intro y
    have hv : φ.val = α.1.val :=
      HodgeAtoms.smoothKFormsToSmoothFormEquiv_val (M)
        (2 + 2) α.1
    rw [hv]
  have hprim_fiber : ∀ y, ContinuousAlternatingMap.pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (σ.val y) (a.val y) = 0 := by
    intro y
    have hfiber := (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
        (M)).2.1 2 (2 + 2)
      ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E)
          (M) 2).symm
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 y
    rw [hprim0] at hfiber
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at hfiber
    have hfiber2 : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        (((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E)
            (M) 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)).1 y)
        (α.1.1 y) = 0 := by
      have h := HodgeAtoms.fibreWedge_eq_pairedWedge (E)
        (((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E)
            (M) 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)).1 y) (α.1.1 y)
      exact h.symm.trans hfiber.symm
    rw [hσfib y, hαfib y, hφreal y] at hfiber2
    rw [← ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
      Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
      (by intro x z; simp [Complex.ofReal_mul]) (σ.val y) (a.val y)] at hfiber2
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : Complex.ofRealCLM (ContinuousAlternatingMap.pairedWedge
          (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (σ.val y) (a.val y) w) = 0 := by
      have h0 : Complex.ofRealCLM.compContinuousAlternatingMap
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (σ.val y) (a.val y)) w = 0 := by
        rw [hfiber2]
        rfl
      exact h0
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_eq_zero] at hw
    exact hw
  have hwedge_fiber : ∀ y, (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
        (M)).1 (2 + 2) (2 + 2) α.1 α.1).1 y)
      = ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂ (φ.val y) (φ.val y) := by
    intro y
    have hfiber := (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
        (M)).2.1 (2 + 2) (2 + 2) α.1 α.1 y
    have h := HodgeAtoms.fibreWedge_eq_pairedWedge (E) (α.1.1 y) (α.1.1 y)
    rw [hαfib y] at h
    change (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
          (M)).1 (2 + 2) (2 + 2) α.1 α.1).1 y)
        = (HodgeAtoms.fibreWedge (E)).1 (α.1.1 y) (α.1.1 y) at hfiber
    rw [hαfib y] at hfiber
    exact hfiber.trans h
  let : Bundle.RiemannianBundle
      (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
    hσ.compatible.riemannianBundle
  have hinner : ∀ (y : M)
      (u w : TangentSpace 𝓘(ℝ, E) y),
      inner ℝ u w = σ.eval₂ y u (hJ y w) :=
    fun y u w => hσ.compatible.metric_inner y u w
  have hω := fun y => TauCeti.SmoothTwoForm.val_eq_alternatingFormEquiv_kahlerForm
    (J := hJ) (σ := σ) hinner y
  have hJorth : ∀ (y : M)
      (u w : TangentSpace 𝓘(ℝ, E) y),
      inner ℝ ((hJ.almostComplexStructureAt y) u) ((hJ.almostComplexStructureAt y) w)
        = inner ℝ u w := by
    intro y u w
    rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact TauCeti.SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq
      (J := hJ) (σ := σ) hinner y u w
  have hdim : ∀ y : M,
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) = 8 := by
    intro y
    have h := (TauCeti.complexManifoldOrientation (E)
      (M)).finrank_tangentSpace_eq y
    rw [h]
    simp [hE]
  have hpoint : ∀ (y : M)
      (w : Fin ((2 + 2) + (2 + 2)) → TangentSpace 𝓘(ℝ, E) y),
      Complex.reCLM.compContinuousAlternatingMap
          (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
            (M)).1 (2 + 2) (2 + 2) α.1 α.1).1 y) w
        = (24 : ℝ)⁻¹
          * TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 4 (a.val y) (a.val y)
          * (ContinuousAlternatingMap.wedgePow (σ.val y) 4) w := by
    intro y w
    rw [hwedge_fiber y, hφreal y,
      ← ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
        (by intro x z; simp [Complex.ofReal_mul]) (a.val y) (a.val y)]
    have h2 : Complex.reCLM.compContinuousAlternatingMap
        (Complex.ofRealCLM.compContinuousAlternatingMap
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (a.val y) (a.val y)))
        = ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (a.val y) (a.val y) := by
      apply ContinuousAlternatingMap.ext
      intro t
      simp
    rw [h2]
    have hprim_y : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (TauCeti.alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) y) 2
          (hJ.almostComplexStructureAt y).kahlerForm) (a.val y) = 0 := by
      rw [← hω y]
      exact hprim_fiber y
    have hw := HodgeAtoms.primitive22_weilIdentity (hJ.almostComplexStructureAt y)
      (hJorth y) (hdim y) (a.val y) (hΘarg y) hprim_y w
    rw [hw, hω y]
  intro y v
  have hcast (n : ℕ) (hn : n = 4) (u : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) y) :
      ContinuousAlternatingMap.wedgePow (σ.val y) 4
        (u ∘ Fin.cast (show 2 * 4 = 2 * n by rw [hn])) =
      ContinuousAlternatingMap.wedgePow (σ.val y) n u := by
    subst n
    rfl
  exact (hpoint y (v ∘ Fin.cast (by rw [hE]))).trans
    (congrArg (fun t : ℝ => (24 : ℝ)⁻¹ *
      TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 4 (a.val y) (a.val y) * t)
      (hcast _ hE v))

/-- Reality makes the real-part projection faithful on a form. -/
private theorem primitive22_mapCoeff_re_ne_zero
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {I : ModelWithCorners ℝ E E} [IsManifold I ∞ M] {k : ℕ}
    (φ : TauCeti.SmoothForm I M ℂ k)
    (hr : ∀ (y : M) (v : Fin k → TangentSpace I y), (φ.val y v).im = 0)
    (hφ : φ ≠ 0) :
    TauCeti.SmoothForm.mapCoeff Complex.reCLM φ ≠ 0 := by
  have ha_re : ∀ (y : M) (v : Fin k → TangentSpace I y),
      (TauCeti.SmoothForm.mapCoeff Complex.reCLM φ).val y v = (φ.val y v).re := by
    intro y v
    rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
    exact Complex.reCLM_apply _
  intro hz
  apply hφ
  apply Subtype.ext
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  apply Complex.ext
  · rw [← ha_re, hz]
    exact Eq.refl _
  · exact hr y v


/-- Integrate the pointwise identity using the positive Kähler volume. -/
private theorem primitive22_topForm_pos
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))
    (α : (HodgeAtoms.closedForms E M).1 (2 + 2))
    (hαtype : HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2) α.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 2 2)
    (hreal : ∀ (y : M) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, E) y), (α.1.1 y u).im = 0)
    (hprim0 : (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 2 (2 + 2)
        ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 = 0)
    (hne : α ≠ 0) (hE : Module.finrank ℂ E = 4) :
    0 < TauCeti.integralTopForm
      ((TauCeti.complexManifoldOrientation E M).reindex
        (finCongr (show 2 * Module.finrank ℂ E = (2 + 2) + (2 + 2) by rw [hE])))
      (fun y => Complex.reCLM.compContinuousAlternatingMap
        (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 (2 + 2) (2 + 2) α.1 α.1).1 y)) := by
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2)
  let φ := e α.1
  let a := TauCeti.SmoothForm.mapCoeff Complex.reCLM φ
  have hr (y : M) (v : Fin (2 + 2) → TangentSpace 𝓘(ℝ, E) y) : (φ.val y v).im = 0 := by
    have hv : φ.val = α.1.val :=
      HodgeAtoms.smoothKFormsToSmoothFormEquiv_val M (2 + 2) α.1
    rw [hv]
    exact hreal y v
  have ha : a ≠ 0 := primitive22_mapCoeff_re_ne_zero φ hr (by
    intro hz
    apply hne
    apply Subtype.ext
    exact e.injective (hz.trans e.toLinearMap.map_zero.symm))
  let : Bundle.RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
    hσ.compatible.riemannianBundle
  let : NeZero (Module.finrank ℂ E) := ⟨by omega⟩
  have hp : 0 < TauCeti.formPowIntegral σ (fun y => (24 : ℝ)⁻¹ *
      TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 4 (a.val y) (a.val y)) := by
    rw [TauCeti.formPowIntegral_const_mul]
    exact mul_pos (by norm_num) (HodgeAtoms.tamingIntegral_normSq_pos σ hσ a ha)
  refine lt_of_lt_of_eq hp ?_
  rw [TauCeti.formPowIntegral_def, TauCeti.integralTopForm_reindex_finCongr]
  apply congrArg (TauCeti.integralTopForm (TauCeti.complexManifoldOrientation E M))
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rw [TauCeti.RoughForm.cast_apply, TauCeti.SmoothForm.wedgePow_apply, _root_.smul_apply,
    smul_eq_mul]
  exact (primitive22_pointwise σ hσ α hαtype hreal hprim0 hE y v).symm

/-- For a nonzero closed real primitive `(2,2)` form `α` on a smooth cubic fourfold with any Kähler metric `g`, the integral of the top form `α ∧ α` over `X(ℂ)` with respect to the complex orientation is a positive real number. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_pos"]
theorem primitiveHodgeRiemann_primitive_form_positive_integral_pos
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    ∀ (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)) (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))) (α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2)),
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2)) α.1 ∈
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).typeForms
              (F := ℂ) 2 2 →
      (∀ (y : (AlgebraicGeometry.ComplexPoint Y)) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (α.1.1 y u).im = 0) →
      (HodgeAtoms.wedgeAlgebra (𝓘(ℝ, Fin 4 → ℂ)) (AlgebraicGeometry.ComplexPoint Y)).1 2 (2 + 2)
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) 2).symm (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ))
            α.1 = 0 →
      α ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ r = primitiveFormIntegral F hF hhom α := by
  intro _fourfold Y X _cp σ hσ α htype hreal hprim hne
  let : AlgebraicGeometry.Smooth Y.hom := hSmooth
  let : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  let : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  let : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  let : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  let : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  let : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  have heq := primitiveFormIntegral_eq_integralTopForm F hF hhom α
  have hdim : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
  exact ⟨_, primitive22_topForm_pos σ hσ α htype hreal hprim hne hdim, heq.symm⟩

end
