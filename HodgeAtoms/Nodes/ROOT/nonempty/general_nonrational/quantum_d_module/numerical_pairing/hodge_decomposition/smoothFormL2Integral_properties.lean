module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smooth_hermitian_form_pairing_integrable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.smoothFormL2Integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smooth_hermitian_form_pairing_integrable_public.integrable_complexAlternatingFormInner
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_k_forms

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms


universe u

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [SecondCountableTopology X] [CompactSpace X]

local notation "A" => Subtype.val (smoothKForms (E := E) X)

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ, E) x))

attribute [local instance] borel

set_option maxHeartbeats 900000 in
/-- The integral is sesquilinear, conjugate-symmetric, and positive definite. -/
@[blueprint "HodgeAtoms.smoothFormL2Integral_properties"]
theorem smoothFormL2Integral_properties (k : ℕ) :
    let B := smoothFormL2Integral g k
    (∀ α β γ, B α (β + γ) = B α β + B α γ) ∧
    (∀ α c β, B α (c • β) = c * B α β) ∧
    (∀ α β γ, B (α + β) γ = B α γ + B β γ) ∧
    (∀ c α β, B (c • α) β = star c * B α β) ∧
    (∀ α β, star (B α β) = B β α) ∧
    (∀ α, (B α α).im = 0 ∧ 0 ≤ (B α α).re ∧ (B α α = 0 ↔ α = 0)) := by
  letI : BorelSpace X := BorelSpace.mk rfl
  letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  letI : IsManifold 𝓘(ℝ, E) 1 X := (inferInstance : IsManifold 𝓘(ℝ, E) ∞ X).of_le (by simp)
  let μ := TauCeti.riemannianVolume 𝓘(ℝ, E) X
  let f (α β : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) (x : X) := complexAlternatingFormInner k (α.1 x) (β.1 x)
  have hInt (α β : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) : Integrable (f α β) μ :=
    integrable_complexAlternatingFormInner g k α β
  have hAdd (α β γ : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) (x : X) : f α (β + γ) x = f α β x + f α γ x := by
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    dsimp only [f]
    simp only [complexAlternatingFormInner_eq_sum b, Submodule.coe_add, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]
  have hSmul (α β : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) (c : ℂ) (x : X) : f α (c • β) x = c * f α β x := by
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    dsimp only [f]
    simp only [complexAlternatingFormInner_eq_sum b, TauCeti.SmoothForm.smul_eq_mapCoeff,
      TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hStar (α β : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) (x : X) : star (f α β x) = f β α x := by
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    simp only [f, complexAlternatingFormInner_eq_sum b, star_sum, star_mul, star_star]
  have hBStar (α β : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) : star (∫ x, f α β x ∂μ) = ∫ x, f β α x ∂μ := by
    calc
      star (∫ x, f α β x ∂μ) = ∫ x, star (f α β x) ∂μ :=
        (integral_conj (μ := μ) (f := f α β)).symm
      _ = ∫ x, f β α x ∂μ := integral_congr_ae (Filter.Eventually.of_forall (hStar α β))
  have hBAdd (α β γ : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) :
      (∫ x, f α (β + γ) x ∂μ) = (∫ x, f α β x ∂μ) + ∫ x, f α γ x ∂μ := by
    simp only [hAdd, integral_add (hInt α β) (hInt α γ)]
  have hBSmul (α β : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) (c : ℂ) :
      (∫ x, f α (c • β) x ∂μ) = c * ∫ x, f α β x ∂μ := by
    simp only [hSmul, integral_const_mul]
  change (∀ α β γ, (∫ x, f α (β + γ) x ∂μ) = (∫ x, f α β x ∂μ) + ∫ x, f α γ x ∂μ) ∧ _
  refine ⟨hBAdd, fun α c β => hBSmul α β c, ?_, ?_, hBStar, ?_⟩
  · intro α β γ
    change (∫ x, f (α + β) γ x ∂μ) = (∫ x, f α γ x ∂μ) + ∫ x, f β γ x ∂μ
    calc
      (∫ x, f (α + β) γ x ∂μ) = star (∫ x, f γ (α + β) x ∂μ) :=
        (hBStar γ (α + β)).symm
      _ = star ((∫ x, f γ α x ∂μ) + ∫ x, f γ β x ∂μ) := by
        rw [hBAdd γ α β]
      _ = (∫ x, f α γ x ∂μ) + ∫ x, f β γ x ∂μ := by
        rw [star_add, hBStar γ α, hBStar γ β]
  · intro c α β
    change (∫ x, f (c • α) β x ∂μ) = star c * ∫ x, f α β x ∂μ
    rw [← hBStar β (c • α), hBSmul, star_mul', hBStar]
  · intro α
    let q (x : X) := (f α α x).re
    have hIm (x : X) : (f α α x).im = 0 := by
      have h := congrArg Complex.im (hStar α α x)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have hq (x : X) : 0 ≤ q x := by
      simp only [q, f, complexAlternatingFormInner_apply]
      exact add_nonneg (TauCeti.alternatingFormInner_self_nonneg _)
        (TauCeti.alternatingFormInner_self_nonneg _)
    have hq0 (x : X) (h : q x = 0) : α.1 x = 0 := by
      simp only [q, f, complexAlternatingFormInner_apply] at h
      obtain ⟨hr, hi⟩ := (add_eq_zero_iff_of_nonneg
        (TauCeti.alternatingFormInner_self_nonneg _)
        (TauCeti.alternatingFormInner_self_nonneg _)).mp h
      rw [TauCeti.alternatingFormInner_self_eq_zero] at hr hi
      apply ContinuousAlternatingMap.ext
      intro v
      apply Complex.ext
      · exact DFunLike.congr_fun hr v
      · exact DFunLike.congr_fun hi v
    change (∫ x, f α α x ∂μ).im = 0 ∧ 0 ≤ (∫ x, f α α x ∂μ).re ∧
      ((∫ x, f α α x ∂μ) = 0 ↔ α = 0)
    have hre : (∫ x, f α α x ∂μ).re = ∫ x, q x ∂μ := (integral_re (hInt α α)).symm
    have him : (∫ x, f α α x ∂μ).im = ∫ x, (f α α x).im ∂μ :=
      (integral_im (hInt α α)).symm
    refine ⟨by simp [him, hIm], by rw [hre]; exact integral_nonneg hq, ?_⟩
    constructor
    · intro h
      apply Subtype.ext
      funext x
      apply hq0
      by_contra hx
      have hc : Continuous q :=
        Complex.continuous_re.comp (continuous_complexAlternatingFormInner g k α α)
      have hp := hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ)
        (HasCompactSupport.of_compactSpace q) hq hx
      rw [← hre, h, Complex.zero_re] at hp
      exact (lt_irrefl 0) hp
    · rintro rfl
      simpa only [zero_smul, zero_mul] using hBSmul (0 : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) (0 : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) 0


end HodgeAtoms
