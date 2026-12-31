module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_pos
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
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_pos.primitive31_weil_identity
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra.fibre_wedge_eq_paired_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.primitive_integral_negative
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Geometry.Manifold.Complex.Orientation
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry Bundle
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- The pointwise Weil identity for a primitive complex `(3,1)` form and its conjugate:
the real part of `α ∧ ᾱ` is a negative multiple of the Kähler volume power. -/
private theorem primitive31_pointwise
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SecondCountableTopology M]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))
    (α : (HodgeAtoms.closedForms E M).1 (3 + 1))
    (ψ : (HodgeAtoms.closedForms E M).1 (3 + 1))
    (hαtype : HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 3 1)
    (hψval : ∀ (y : M) (u : Fin (3 + 1) → TangentSpace 𝓘(ℝ, E) y),
      (ψ.1.1 y) u = starRingEnd ℂ ((α.1.1 y) u))
    (hprim0 : (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 2 (3 + 1)
        ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 = 0)
    (hE : Module.finrank ℂ E = 4) :
    letI : Bundle.RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
      hσ.compatible.riemannianBundle
    ∀ (y : M) (v : Fin (2 * Module.finrank ℂ E) → TangentSpace 𝓘(ℝ, E) y),
      Complex.reCLM.compContinuousAlternatingMap
          (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 (3 + 1) (3 + 1) α.1 ψ.1).1 y)
        (v ∘ Fin.cast (show (3 + 1) + (3 + 1) = 2 * Module.finrank ℂ E from by rw [hE]))
        = (-(24 : ℝ)⁻¹)
          * (TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
              ((TauCeti.SmoothForm.mapCoeff Complex.reCLM
                (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1)).val y)
              ((TauCeti.SmoothForm.mapCoeff Complex.reCLM
                (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1)).val y) +
            TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
              ((TauCeti.SmoothForm.mapCoeff Complex.imCLM
                (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1)).val y)
              ((TauCeti.SmoothForm.mapCoeff Complex.imCLM
                (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1)).val y))
          * (ContinuousAlternatingMap.wedgePow (σ.val y) (Module.finrank ℂ E)) v := by
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1)
  let φ := e α.1
  let x := TauCeti.SmoothForm.mapCoeff Complex.reCLM φ
  let yv := TauCeti.SmoothForm.mapCoeff Complex.imCLM φ
  have hax : ∀ y, x.val y = Complex.reCLM.compContinuousAlternatingMap (φ.val y) := by
    intro y
    apply ContinuousAlternatingMap.ext
    intro w
    dsimp only [x]
    rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
    exact Eq.refl _
  have hay : ∀ y, yv.val y = Complex.imCLM.compContinuousAlternatingMap (φ.val y) := by
    intro y
    apply ContinuousAlternatingMap.ext
    intro w
    dsimp only [yv]
    rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
    exact Eq.refl _
  have haxv : ∀ (y : M) (w : Fin (3 + 1) → TangentSpace 𝓘(ℝ, E) y),
      x.val y w = (φ.val y w).re := by
    intro y w
    rw [hax y]
    simp [Complex.reCLM_apply]
  have hayv : ∀ (y : M) (w : Fin (3 + 1) → TangentSpace 𝓘(ℝ, E) y),
      yv.val y w = (φ.val y w).im := by
    intro y w
    rw [hay y]
    simp [Complex.imCLM_apply]
  let hJ := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (E)
    (M)
  have hd : ∀ y, (hJ.toEndomorphism y).alternatingDerivation (φ.val y) =
      (2 * Complex.I) • (φ.val y) := by
    intro y
    have h := ((hJ.mem_typeForms 3 1 φ).mp hαtype).apply y
    have h2 := h.alternatingDerivation_eq
    rw [h2]
    congr 1
    norm_num
  have hΘarg : ∀ (y : M) (v : Fin (3 + 1) → TangentSpace 𝓘(ℝ, E) y),
      (∑ i, φ.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i)))) =
        (2 * Complex.I) * (φ.val y v) := by
    intro y v
    have hΘφ := ContinuousLinearMap.alternatingDerivation_apply (hJ.toEndomorphism y)
      (φ.val y) v
    rw [hd y] at hΘφ
    have h1 : ∀ i, φ.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i))) =
        φ.val y (Function.update v i ((hJ.toEndomorphism y) (v i))) := by
      intro i
      rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← hΘφ]
    simp [smul_eq_mul]
  have hΘxy : ∀ y v, (∑ i, x.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i)))) =
        -2 * yv.val y v ∧
      (∑ i, yv.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i)))) =
        2 * x.val y v := by
    intro y v
    have hφ := hΘarg y v
    constructor
    · have hre : (∑ i, x.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i)))) =
          ((∑ i, φ.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i)))).re) := by
        rw [← Complex.reCLM_apply, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [haxv]
        rfl
      rw [hre, hφ, hayv]
      simp [Complex.mul_re, Complex.mul_im, mul_assoc] <;> ring
    · have him : (∑ i, yv.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i)))) =
          ((∑ i, φ.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i)))).im) := by
        rw [← Complex.imCLM_apply, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hayv]
        rfl
      rw [him, hφ, haxv]
      simp [Complex.mul_re, Complex.mul_im, mul_assoc] <;> ring
  have hΘ2x : ∀ y v, (∑ i, ∑ j, x.val y (Function.update
        (Function.update v i ((hJ.almostComplexStructureAt y) (v i))) j
        ((hJ.almostComplexStructureAt y)
          ((Function.update v i ((hJ.almostComplexStructureAt y) (v i))) j)))) =
      -4 * x.val y v := by
    intro y v
    have step1 : ∀ i, (∑ j, x.val y (Function.update
          (Function.update v i ((hJ.almostComplexStructureAt y) (v i))) j
          ((hJ.almostComplexStructureAt y)
            ((Function.update v i ((hJ.almostComplexStructureAt y) (v i))) j)))) =
        -2 * yv.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i))) :=
      fun i => (hΘxy y _).1
    rw [Finset.sum_congr rfl (fun i _ => step1 i), ← Finset.mul_sum, (hΘxy y v).2]
    ring
  have hΘ2y : ∀ y v, (∑ i, ∑ j, yv.val y (Function.update
        (Function.update v i ((hJ.almostComplexStructureAt y) (v i))) j
        ((hJ.almostComplexStructureAt y)
          ((Function.update v i ((hJ.almostComplexStructureAt y) (v i))) j)))) =
      -4 * yv.val y v := by
    intro y v
    have step1 : ∀ i, (∑ j, yv.val y (Function.update
          (Function.update v i ((hJ.almostComplexStructureAt y) (v i))) j
          ((hJ.almostComplexStructureAt y)
            ((Function.update v i ((hJ.almostComplexStructureAt y) (v i))) j)))) =
        2 * x.val y (Function.update v i ((hJ.almostComplexStructureAt y) (v i))) :=
      fun i => (hΘxy y _).2
    rw [Finset.sum_congr rfl (fun i _ => step1 i), ← Finset.mul_sum, (hΘxy y v).1]
    ring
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
        (3 + 1) α.1
    rw [hv]
  have hfiberC : ∀ y, ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        (((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)).1 y) (α.1.1 y) = 0 := by
    intro y
    have hfiber := (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
        (M)).2.1 2 (3 + 1)
      ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E)
          (M) 2).symm
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 y
    rw [hprim0] at hfiber
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at hfiber
    have h := HodgeAtoms.fibreWedge_eq_pairedWedge (E)
      ((((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E)
          (M) 2).symm
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)).1 y)) (α.1.1 y)
    exact h.symm.trans hfiber.symm
  have hφdecomp : ∀ y, φ.val y =
      Complex.ofRealCLM.compContinuousAlternatingMap (x.val y) +
        Complex.I • (Complex.ofRealCLM.compContinuousAlternatingMap (yv.val y)) := by
    intro y
    ext w
    simp only [ContinuousAlternatingMap.add_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      Complex.ofRealCLM_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [haxv y w, hayv y w, mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hψfibereq : ∀ y, ψ.1.1 y =
      Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (φ.val y) := by
    intro y
    ext w
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
    change (ψ.1.1 y) w = (starRingEnd ℂ) ((φ.val y) w)
    rw [hψval y w, hαfib y]
  have hconjφdecomp : ∀ y, Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (φ.val y) =
      Complex.ofRealCLM.compContinuousAlternatingMap (x.val y) +
        (-Complex.I) • (Complex.ofRealCLM.compContinuousAlternatingMap (yv.val y)) := by
    intro y
    ext w
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousAlternatingMap.add_apply,
      Complex.ofRealCLM_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change (starRingEnd ℂ) ((φ.val y) w) =
      ((x.val y w : ℂ)) + (-Complex.I) * ((yv.val y w : ℂ))
    rw [haxv y w, hayv y w]
    have hconj : ∀ z : ℂ, (starRingEnd ℂ) z = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
      intro z
      simp [Complex.ext_iff, Complex.mul_re, Complex.mul_im]
    rw [hconj]
    ring
  have hprimxy : ∀ y, ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (σ.val y) (x.val y) = 0 ∧
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (σ.val y) (yv.val y) = 0 := by
    intro y
    have hfiber2 : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
          (ContinuousLinearMap.mul ℝ ℂ).continuous₂
          (Complex.ofRealCLM.compContinuousAlternatingMap (σ.val y)) (φ.val y) = 0 := by
      rw [← hσfib y, ← hαfib y]
      exact hfiberC y
    rw [hφdecomp y, ContinuousAlternatingMap.pairedWedge_add_right,
      ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul
        (c := Complex.I) (d := Complex.I)
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        (fun a b => by show a * (Complex.I * b) = Complex.I * (a * b); rw [← mul_assoc, mul_comm a Complex.I, mul_assoc])] at hfiber2
    rw [← ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
      Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
      (by intro x z; simp [Complex.ofReal_mul]) (σ.val y) (x.val y),
      ← ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
      Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
      (by intro x z; simp [Complex.ofReal_mul]) (σ.val y) (yv.val y)] at hfiber2
    constructor
    · ext w
      have hw : ((Complex.ofRealCLM.compContinuousAlternatingMap
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (σ.val y) (x.val y))) w +
          Complex.I • ((Complex.ofRealCLM.compContinuousAlternatingMap
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (σ.val y) (yv.val y))) w)) = 0 := by
        simpa [ContinuousAlternatingMap.add_apply] using
          (ContinuousAlternatingMap.ext_iff.mp hfiber2 w)
      have hre := congrArg Complex.re hw
      simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
        Complex.ofRealCLM_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hre
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im] at hre
      simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      simpa using hre
    · ext w
      have hw : ((Complex.ofRealCLM.compContinuousAlternatingMap
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (σ.val y) (x.val y))) w +
          Complex.I • ((Complex.ofRealCLM.compContinuousAlternatingMap
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (σ.val y) (yv.val y))) w)) = 0 := by
        simpa [ContinuousAlternatingMap.add_apply] using
          (ContinuousAlternatingMap.ext_iff.mp hfiber2 w)
      have him := congrArg Complex.im hw
      simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
        Complex.ofRealCLM_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at him
      simp [Complex.add_im, Complex.mul_re, Complex.mul_im] at him
      simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      simpa using him
  have hcomm_map : ∀ y, ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (yv.val y) (x.val y) =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (x.val y) (yv.val y) := by
    intro y
    ext w
    exact (ContinuousAlternatingMap.pairedWedge_comm_of_even
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (fun a b => mul_comm a b)
      ⟨8, by norm_num⟩ (x.val y) (yv.val y) w).symm
  have hexpand : ∀ y, ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂ (φ.val y)
        (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (φ.val y)) =
      Complex.ofRealCLM.compContinuousAlternatingMap
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (x.val y) (x.val y)) +
        Complex.ofRealCLM.compContinuousAlternatingMap
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (yv.val y) (yv.val y)) := by
    intro y
    rw [hconjφdecomp y, hφdecomp y,
      ContinuousAlternatingMap.pairedWedge_add_left,
      ContinuousAlternatingMap.pairedWedge_add_right,
      ContinuousAlternatingMap.pairedWedge_add_right,
      ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul
        (c := Complex.I) (d := Complex.I)
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        (fun a b => by show (Complex.I * a) * b = Complex.I * (a * b); rw [mul_assoc]),
      ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul
        (c := -Complex.I) (d := -Complex.I)
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        (fun a b => by show a * ((-Complex.I) * b) = (-Complex.I) * (a * b); rw [← mul_assoc, mul_comm a (-Complex.I), mul_assoc]),
      ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul
        (c := Complex.I) (d := Complex.I)
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        (fun a b => by show (Complex.I * a) * b = Complex.I * (a * b); rw [mul_assoc]),
      ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul
        (c := -Complex.I) (d := -Complex.I)
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        (fun a b => by show a * ((-Complex.I) * b) = (-Complex.I) * (a * b); rw [← mul_assoc, mul_comm a (-Complex.I), mul_assoc]),
      smul_smul]
    have hII : Complex.I * (-Complex.I) = (1 : ℂ) := by simp
    rw [hII, one_smul,
      ← ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
        (by intro x z; simp [Complex.ofReal_mul]) (x.val y) (x.val y),
      ← ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
        (by intro x z; simp [Complex.ofReal_mul]) (x.val y) (yv.val y),
      ← ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
        (by intro x z; simp [Complex.ofReal_mul]) (yv.val y) (x.val y),
      ← ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
        (by intro x z; simp [Complex.ofReal_mul]) (yv.val y) (yv.val y),
      hcomm_map y, neg_smul]
    abel
  have hwedge_fiber : ∀ y, (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
        (M)).1 (3 + 1) (3 + 1) α.1 ψ.1).1 y)
      = ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂ (φ.val y)
        (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (φ.val y)) := by
    intro y
    have hfiber := (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
        (M)).2.1 (3 + 1) (3 + 1) α.1 ψ.1 y
    have h := HodgeAtoms.fibreWedge_eq_pairedWedge (E) (α.1.1 y) (ψ.1.1 y)
    rw [hαfib y, hψfibereq y] at h
    change (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
          (M)).1 (3 + 1) (3 + 1) α.1 ψ.1).1 y)
        = (HodgeAtoms.fibreWedge (E)).1 (α.1.1 y) (ψ.1.1 y) at hfiber
    rw [hαfib y, hψfibereq y] at hfiber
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
  have hweilx : ∀ y w, ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (x.val y) (x.val y) w =
      (-(24 : ℝ)⁻¹) * TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
          (x.val y) (x.val y) *
        (ContinuousAlternatingMap.wedgePow (σ.val y) 4) w := by
    intro y w
    have hprim : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (TauCeti.alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) y) 2
          (hJ.almostComplexStructureAt y).kahlerForm) (x.val y) = 0 :=
      hω y ▸ (hprimxy y).1
    have h := HodgeAtoms.primitive31_weilIdentity (hJ.almostComplexStructureAt y)
      (hJorth y) (hdim y) (x.val y) (hΘ2x y) hprim w
    rwa [← hω y] at h
  have hweily : ∀ y w, ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (yv.val y) (yv.val y) w =
      (-(24 : ℝ)⁻¹) * TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
          (yv.val y) (yv.val y) *
        (ContinuousAlternatingMap.wedgePow (σ.val y) 4) w := by
    intro y w
    have hprim : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (TauCeti.alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) y) 2
          (hJ.almostComplexStructureAt y).kahlerForm) (yv.val y) = 0 :=
      hω y ▸ (hprimxy y).2
    have h := HodgeAtoms.primitive31_weilIdentity (hJ.almostComplexStructureAt y)
      (hJorth y) (hdim y) (yv.val y) (hΘ2y y) hprim w
    rwa [← hω y] at h
  have hpoint : ∀ (y : M) (w : Fin ((3 + 1) + (3 + 1)) → TangentSpace 𝓘(ℝ, E) y),
      Complex.reCLM.compContinuousAlternatingMap
          (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E)
            (M)).1 (3 + 1) (3 + 1) α.1 ψ.1).1 y) w
        = (-(24 : ℝ)⁻¹)
          * (TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
              (x.val y) (x.val y) +
            TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
              (yv.val y) (yv.val y))
          * (ContinuousAlternatingMap.wedgePow (σ.val y) 4) w := by
    intro y w
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      Complex.reCLM_apply]
    rw [hwedge_fiber y, hexpand y]
    simp only [ContinuousAlternatingMap.add_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      Complex.ofRealCLM_apply, Complex.add_re, Complex.ofReal_re]
    rw [hweilx y w, hweily y w]
    ring
  intro y v
  have hcast (n : ℕ) (hn : n = 4) (u : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) y) :
      ContinuousAlternatingMap.wedgePow (σ.val y) 4
        (u ∘ Fin.cast (show 2 * 4 = 2 * n by rw [hn])) =
      ContinuousAlternatingMap.wedgePow (σ.val y) n u := by
    subst n
    rfl
  exact (hpoint y (v ∘ Fin.cast (by rw [hE]))).trans
    (congrArg (fun t : ℝ => (-(24 : ℝ)⁻¹) *
      (TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
          ((TauCeti.SmoothForm.mapCoeff Complex.reCLM
            (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1)).val y)
          ((TauCeti.SmoothForm.mapCoeff Complex.reCLM
            (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1)).val y) +
        TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
          ((TauCeti.SmoothForm.mapCoeff Complex.imCLM
            (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1)).val y)
          ((TauCeti.SmoothForm.mapCoeff Complex.imCLM
            (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1)).val y)) * t)
      (hcast _ hE v))
/-- Integrate the pointwise identity using the positive Kähler volume. -/
private theorem primitive31_topForm_neg
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))
    (α : (HodgeAtoms.closedForms E M).1 (3 + 1))
    (ψ : (HodgeAtoms.closedForms E M).1 (3 + 1))
    (hαtype : HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1) α.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 3 1)
    (hψval : ∀ (y : M) (u : Fin (3 + 1) → TangentSpace 𝓘(ℝ, E) y),
      (ψ.1.1 y) u = starRingEnd ℂ ((α.1.1 y) u))
    (hprim0 : (HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 2 (3 + 1)
        ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 = 0)
    (hne : α ≠ 0) (hE : Module.finrank ℂ E = 4) :
    TauCeti.integralTopForm
      ((TauCeti.complexManifoldOrientation E M).reindex
        (finCongr (show 2 * Module.finrank ℂ E = (3 + 1) + (3 + 1) by rw [hE])))
      (fun y => Complex.reCLM.compContinuousAlternatingMap
        (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 (3 + 1) (3 + 1) α.1 ψ.1).1 y)) < 0 := by
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (3 + 1)
  let φ := e α.1
  let x := TauCeti.SmoothForm.mapCoeff Complex.reCLM φ
  let yv := TauCeti.SmoothForm.mapCoeff Complex.imCLM φ
  have hφne : φ ≠ 0 := by
    intro hz
    apply hne
    apply Subtype.ext
    exact e.injective (hz.trans e.toLinearMap.map_zero.symm)
  have hx_or : x ≠ 0 ∨ yv ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hφne
    apply Subtype.ext
    funext y
    apply ContinuousAlternatingMap.ext
    intro w
    have hdecomp : φ.val y w = ((x.val y w : ℝ) : ℂ) + Complex.I * ((yv.val y w : ℝ) : ℂ) := by
      have haxv : x.val y w = (φ.val y w).re := by
        simp [x, TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
          Complex.reCLM_apply]
      have hayv : yv.val y w = (φ.val y w).im := by
        simp [yv, TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
          Complex.imCLM_apply]
      rw [haxv, hayv, mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    rw [hdecomp, hcon.1, hcon.2]
    simp
  letI : Bundle.RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, E) y) :=
    hσ.compatible.riemannianBundle
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  letI : IsContinuousRiemannianBundle E
      (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  let : NeZero (Module.finrank ℂ E) := ⟨by omega⟩
  have hnonneg : ∀ a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ (3 + 1),
      0 ≤ TauCeti.formPowIntegral σ
        (fun y => TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
          (a.val y) (a.val y)) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, LinearMap.zero_apply]
      show (0 : ℝ) ≤ TauCeti.formPowIntegral σ 0
      rw [TauCeti.formPowIntegral_zero]
    · exact (HodgeAtoms.tamingIntegral_normSq_pos σ hσ a ha).le
  have hp : 0 < TauCeti.formPowIntegral σ
      (fun y => TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
          (x.val y) (x.val y) +
        TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
          (yv.val y) (yv.val y)) := by
    have hcont : ∀ a : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ (3 + 1),
        Continuous (fun y => TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
          (a.val y) (a.val y)) := by
      intro a
      exact (a.isSmoothForm.of_le (by simp)).continuous_alternatingFormInner
        (a.isSmoothForm.of_le (by simp))
    rw [TauCeti.formPowIntegral_add σ (hcont x) (hcont yv)]
    rcases hx_or with hx | hy
    · exact add_pos_of_pos_of_nonneg
        (HodgeAtoms.tamingIntegral_normSq_pos σ hσ x hx) (hnonneg yv)
    · exact add_pos_of_nonneg_of_pos (hnonneg x)
        (HodgeAtoms.tamingIntegral_normSq_pos σ hσ yv hy)
  have hneg : TauCeti.integralTopForm
      ((TauCeti.complexManifoldOrientation E M).reindex
        (finCongr (show 2 * Module.finrank ℂ E = (3 + 1) + (3 + 1) by rw [hE])))
      (fun y => Complex.reCLM.compContinuousAlternatingMap
        (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) M).1 (3 + 1) (3 + 1) α.1 ψ.1).1 y)) =
      TauCeti.formPowIntegral σ
        (fun y => (-(24 : ℝ)⁻¹) *
          (TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
              (x.val y) (x.val y) +
            TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (3 + 1)
              (yv.val y) (yv.val y))) := by
    rw [TauCeti.formPowIntegral_def, TauCeti.integralTopForm_reindex_finCongr]
    apply congrArg (TauCeti.integralTopForm (TauCeti.complexManifoldOrientation E M))
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rw [TauCeti.RoughForm.cast_apply, TauCeti.SmoothForm.wedgePow_apply, _root_.smul_apply,
      smul_eq_mul]
    rw [primitive31_pointwise σ hσ α ψ hαtype hψval hprim0 hE y v]
  rw [hneg, TauCeti.formPowIntegral_const_mul]
  exact mul_neg_of_neg_of_pos (by norm_num) hp

/-- For a nonzero closed primitive complex `(3,1)`-form `α` on a smooth cubic fourfold
with any Kähler metric, together with its pointwise conjugate `ψ`, the integral of the
real part of `α ∧ ψ` over `X(ℂ)` with the complex orientation is a negative real number. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_pos31"]
theorem primitiveHodgeRiemann_primitive_form_positive_integral_neg31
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
    ∀ (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)) (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))) (α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1)) (ψ : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1)),
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (3 + 1)) α.1 ∈
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).typeForms
              (F := ℂ) 3 1 →
      (∀ (y : (AlgebraicGeometry.ComplexPoint Y)) (u : Fin (3 + 1) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (ψ.1.1 y) u = starRingEnd ℂ ((α.1.1 y) u)) →
      (HodgeAtoms.wedgeAlgebra (𝓘(ℝ, Fin 4 → ℂ)) (AlgebraicGeometry.ComplexPoint Y)).1 2 (3 + 1)
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) 2).symm (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ))
            α.1 = 0 →
      α ≠ 0 →
      ∃ r : ℝ, r < 0 ∧ r = TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y)).reindex
          (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (3 + 1) + (3 + 1) by simp)))
        (fun y => Complex.reCLM.compContinuousAlternatingMap
          (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
            (3 + 1) (3 + 1) α.1 ψ.1).1 y)) := by
  intro _fourfold Y X _cp σ hσ α ψ htype hψval hprim hne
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
  have hdim : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
  exact ⟨_, primitive31_topForm_neg σ hσ α ψ htype hψval hprim hne hdim, rfl⟩

end



