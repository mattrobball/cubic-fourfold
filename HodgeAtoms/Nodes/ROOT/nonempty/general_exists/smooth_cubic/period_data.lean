module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.period_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.fermat
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.derivative_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.equation_of_gradient
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.transport_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.period_type
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

public section

open MvPolynomial TauCeti Projectivization Filter Topology
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

namespace SmoothCubicEquation

/-- Integration against a bilinear map that first applies a linear function to the coefficients. -/
theorem integral_wedgeWith_mul_comp (F : SmoothCubicEquation) (L : ℂ →L[ℝ] ℝ)
    (T : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4) (b : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℝ 4) :
    integralTopForm F.orientation
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℝ ℝ).comp L) T b).val =
      integralTopForm F.orientation (SmoothForm.wedge (SmoothForm.mapCoeff L T) b).val := by
  rw [SmoothForm.wedge_def, SmoothForm.wedgeWith_mapCoeff_left]

/-- **The periods of the cubic fourfolds near the Fermat cubic.** Let `P j` be homogeneous cubic
polynomials and `F₀` the Fermat cubic, written as `∑ a₀ j • P j`. For a finite-dimensional linear family
`β` of closed real four-forms on the fourfold of `F₀` there are a radius `r`, closed complex four-forms
`R D` with the values of the derivative form on the cone, and a smooth family `Per` of linear maps, such
that: a parameter killed by all derivatives of `Per` at `a₀` is orthogonal to the real and imaginary
parts of all `R D`; and for each `a` in the ball of radius `r` around `a₀` there is a diffeomorphism onto
the fourfold of `∑ a j • P j` which preserves the class of the Kähler form and is such that the
parameters carried to classes of type `(2,2)` are killed by `Per a`. -/
@[blueprint "nl_period_data"]
theorem exists_period_data {J : Type*} [Fintype J]
    (P : J → MvPolynomial (Fin (3 + 1 + 2)) ℂ) (hP : ∀ j, (P j).IsHomogeneous (2 + 1))
    (F₀ : SmoothCubicEquation) (hF : F₀.form = ∑ i, X i ^ 3) (a₀ : J → ℂ)
    (ha₀ : F₀.form = ∑ j, a₀ j • P j)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (β : V →ₗ[ℝ] TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4) :
    ∃ r > 0, ∃ R : (J → ℂ) → SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F₀.Points ℂ 4,
      (∀ D, mextDeriv (R D).val = 0) ∧
      (∀ D, HasConeValue (R D) (periodDerivativeLift (∑ i, X i ^ 3) (∑ j, D j • P j))) ∧
      ∃ Per : (J → ℂ) → V →L[ℝ] (Fin 2 → ℝ), ContDiff ℝ ∞ Per ∧
        (∀ v, (∀ D, fderiv ℝ Per a₀ D v = 0) → ∀ D,
          integralTopForm F₀.orientation (SmoothForm.wedge
              (SmoothForm.mapCoeff Complex.reCLM (R D)) (β v).1).val = 0 ∧
            integralTopForm F₀.orientation (SmoothForm.wedge
              (SmoothForm.mapCoeff Complex.imCLM (R D)) (β v).1).val = 0) ∧
        ∀ a ∈ Metric.ball a₀ r, ∃ (E : SmoothCubicEquation)
          (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ E.Points),
          E.form = ∑ j, a j • P j ∧
          F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 E.closedKahlerForm) =
            F₀.realClass 2 F₀.closedKahlerForm ∧
          ∀ v, E.complexClass (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 (β v)) ∈
            (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2 → Per a v = 0 := by
  have hsum : ∑ j, a₀ j • P j = ∑ i, X i ^ 3 := ha₀.symm.trans hF
  have hgrad₀ : ∀ x : Fin (3 + 1 + 2) → ℂ, x ≠ 0 →
      ∃ i, eval x (pderiv i (∑ j, a₀ j • P j)) ≠ 0 := by
    rw [hsum]
    exact fun x hx => exists_pderiv_fermatCubic_ne hx
  obtain ⟨Φ, hΦ, hΦ0, hΦd, r, hr, hball⟩ :=
    exists_hypersurface_transport (n := 5) (d := 2) P hP a₀ hgrad₀
  let B : ContDiffBump a₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  obtain ⟨W, hW⟩ := exists_cutoff_periodForm (k := 3) (d := 2) rfl P hP B B.contDiff (by
    intro a ha
    rw [B.tsupport_eq] at ha
    exact (hball a (Metric.closedBall_subset_ball (by change r / 2 < r; linarith) ha)).1)
  have hW1 (a : J → ℂ) (ha : a ∈ Metric.ball a₀ (r / 4))
      (x : puncturedSpace (Fin (3 + 1 + 2) → ℂ)) (e : Fin (3 + 1) → J → ℂ)
      (v : Fin (3 + 1) → Fin (3 + 1 + 2) → ℂ) :
      W.val (a, mkNonzero ℂ (3 + 1 + 1) x)
          (fun j => (e j, mfderiv 𝓘(ℝ, Fin (3 + 1 + 2) → ℂ) 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ)
            (mkNonzero ℂ (3 + 1 + 1)) x (v j))) =
        periodLift (∑ j, a j • P j) (x : Fin (3 + 1 + 2) → ℂ) v := by
    refine (hW a x e v).trans ?_
    rw [B.one_of_mem_closedBall (Metric.ball_subset_closedBall ha), one_smul]
  have hf (a : J → ℂ) : ContMDiff 𝓘(ℝ, Fin 4 → ℂ) (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ)) ∞
      (fun x => (a, Φ (a, F₀.toProjective x))) :=
    contMDiff_const.prodMk (hΦ.comp (contMDiff_const.prodMk F₀.contMDiff_toProjective))
  -- the fourfold of a nearby parameter
  have near (a : J → ℂ) (ha : a ∈ Metric.ball a₀ (r / 4)) : ∃ (E : SmoothCubicEquation)
      (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ E.Points),
      E.form = ∑ j, a j • P j ∧ (∀ x : Fin 6 → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i E.form) ≠ 0) ∧
      F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 E.closedKahlerForm) =
        F₀.realClass 2 F₀.closedKahlerForm ∧
      ∃ Ω : SmoothForm 𝓘(ℝ, Fin 5 → ℂ) (ℙ ℂ (Fin (5 + 1) → ℂ)) ℂ 4,
        (∀ (x : puncturedSpace (Fin (5 + 1) → ℂ)) (v : Fin 4 → Fin (5 + 1) → ℂ),
          Ω.val (mkNonzero ℂ 5 x) (fun j => mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ)
            (mkNonzero ℂ 5) x (v j)) = periodLift (n := 4) E.form x v) ∧
        SmoothForm.mpullback _ (hf a) W = SmoothForm.mpullback ψ ψ.contMDiff
          (SmoothForm.mpullback E.toProjective E.contMDiff_toProjective Ω) ∧
        mextDeriv (SmoothForm.mpullback _ (hf a) W).val = 0 := by
    obtain ⟨hg, hΨ, himg⟩ := hball a (Metric.ball_subset_ball (by linarith) ha)
    obtain ⟨E, hE⟩ := exists_equation_of_gradient (∑ j, a j • P j)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hP j)) hg
    obtain ⟨ψ, hψ, hψk⟩ := exists_transport_diffeomorph P F₀ a₀ ha₀ Φ hΦ hΦ0 a E hE hΨ himg
    have hgE : ∀ x : Fin 6 → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i E.form) ≠ 0 := by
      rw [hE]
      exact hg
    exact ⟨E, ψ, hE, hgE, hψk, mextDeriv_transport_eq_zero F₀ E P a hE hgE W (hW1 a ha) ψ _ (hf a)
      fun x => congrArg (Prod.mk a) (hψ x).symm⟩
  let L : Fin 2 → ℂ →L[ℝ] ℝ := ![Complex.reCLM, Complex.imCLM]
  let β' : V →ₗ[ℝ] SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F₀.Points ℝ 4 :=
    (TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4).subtype.comp β
  obtain ⟨Per, hPs, hPv, hPd⟩ := exists_periodMap (k := 3) (l := 4) F₀.orientation
    (fun j => (ContinuousLinearMap.mul ℝ ℝ).comp (L j)) hΦ F₀.contMDiff_toProjective W β'
    (fun v => (TauCeti.mem_closedForms _ _).mp (β v).2)
  refine ⟨r / 4, by positivity, fun D => velocityForm (lineFamily Φ F₀.toProjective a₀ D)
    (contMDiff_lineFamily hΦ F₀.contMDiff_toProjective a₀ D) W 0, fun D => ?_, fun D => ?_, Per, hPs,
    fun v hv D => ?_, fun a ha => ?_⟩
  · refine mextDeriv_velocityForm_eq_zero _ _ W 0 ?_
    have hc : Tendsto (fun u : ℝ => a₀ + u • D) (𝓝 0) (𝓝 a₀) := by
      have h : Continuous fun u : ℝ => a₀ + u • D := by fun_prop
      simpa using h.tendsto 0
    filter_upwards [hc (Metric.ball_mem_nhds a₀ (by positivity : 0 < r / 4))] with u hu
    obtain ⟨-, -, -, -, -, -, -, -, h⟩ := near _ hu
    refine Eq.trans (congrArg (fun T : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F₀.Points ℂ 4 =>
      mextDeriv T.val) ?_) h
    exact SmoothForm.mpullback_congr _ _ (funext fun x => lineFamily_apply Φ F₀.toProjective a₀ D u x) W
  · have h := F₀.hasConeValue_velocityForm P a₀ hgrad₀ W
      (Filter.eventually_of_mem (Metric.ball_mem_nhds a₀ (by positivity : 0 < r / 4)) hW1)
      Φ hΦ hΦ0 hΦd D
    rwa [hsum] at h
  · have h (j : Fin 2) := (hPd a₀ D v j).symm.trans (congrFun (hv D) j)
    exact ⟨(F₀.integral_wedgeWith_mul_comp Complex.reCLM _ _).symm.trans (h 0),
      (F₀.integral_wedgeWith_mul_comp Complex.imCLM _ _).symm.trans (h 1)⟩
  · obtain ⟨E, ψ, hE, hgE, hψk, Ω, hΩ, hpb, hcl⟩ := near a ha
    refine ⟨E, ψ, hE, hψk, fun v hv => funext fun j => ?_⟩
    refine (hPv a v j).trans ((F₀.integral_wedgeWith_mul_comp (L j) _ _).trans ?_)
    have hw : SmoothForm.mapCoeff (L j) (SmoothForm.mpullback _ (hf a) W) ∈
        TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4 := by
      have hc : SmoothForm.mpullback _ (hf a) W ∈ complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4 := by
        rw [mem_complexClosedForms]
        exact Subtype.ext (by simpa using hcl)
      have h2 := (mem_complexClosedForms_iff_realPart_imaginaryPart _ _).mp hc
      fin_cases j
      · exact h2.1
      · exact h2.2
    refine (F₀.pairing_def ⟨_, hw⟩ (β v)).symm.trans ?_
    refine pairing_eq_zero_of_transport F₀ E ψ hψk hgE Ω hΩ (L j) ⟨_, hw⟩ (β v) ?_ hv
    exact congrArg (SmoothForm.mapCoeff (L j)) (hpb.trans (SmoothForm.mpullback_mpullback _ _ _ _ Ω))

end SmoothCubicEquation

end HodgeAtoms
