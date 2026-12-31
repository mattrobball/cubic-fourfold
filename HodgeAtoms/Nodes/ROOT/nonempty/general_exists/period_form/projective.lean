module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.projective.punctured_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.gradient_open
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Descent
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Basic

public section

open MvPolynomial TauCeti Projectivization
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace HodgeAtoms

variable {J : Type*} [Fintype J] {k d : ℕ}

/-- The family of period lifts, cut off by a function `χ` of the coefficients that vanishes where the
gradient of the polynomial has a zero other than the origin, is smooth outside `x = 0`. -/
theorem contDiffAt_cutoff_periodLift (P : J → MvPolynomial (Fin (k + 1 + 2)) ℂ)
    (χ : (J → ℂ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ a ∈ tsupport χ, ∀ x : Fin (k + 1 + 2) → ℂ, x ≠ 0 →
      ∃ i, eval x (pderiv i (∑ j, a j • P j)) ≠ 0)
    (q : (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (J → ℂ) × (Fin (k + 1 + 2) → ℂ) =>
      χ q.1 • (periodLift (∑ j, q.1 j • P j) q.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (J → ℂ) (Fin (k + 1 + 2) → ℂ))) q := by
  by_cases ha : q.1 ∈ tsupport χ
  · have h1 : ContDiffAt ℝ ∞ (fun q : (J → ℂ) × (Fin (k + 1 + 2) → ℂ) => χ q.1) q :=
      hχ.contDiffAt.comp q contDiffAt_fst
    have h2 := contDiffAt_periodLift_param (fun a : J → ℂ => ∑ j, a j • P j) q
      (fun i => (contDiff_eval_pderiv_sum P i).contDiffAt) (hs q.1 ha q.2 hq)
    exact h1.smul ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℂ)
      (ι := Fin (k + 1)) (ContinuousLinearMap.snd ℝ (J → ℂ)
        (Fin (k + 1 + 2) → ℂ))).contDiff.contDiffAt.comp q h2)
  · have h0 : χ =ᶠ[𝓝 q.1] 0 := notMem_tsupport_iff_eventuallyEq.mp ha
    have h1 : (fun q : (J → ℂ) × (Fin (k + 1 + 2) → ℂ) =>
        χ q.1 • (periodLift (∑ j, q.1 j • P j) q.2).compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ (J → ℂ) (Fin (k + 1 + 2) → ℂ))) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [continuousAt_fst.eventually h0] with q' hq'
      rw [show χ q'.1 = 0 from hq']
      exact zero_smul ℝ ((periodLift (∑ j, q'.1 j • P j) q'.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (J → ℂ) (Fin (k + 1 + 2) → ℂ)))
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- **The period form on projective space.** Let `P j` be finitely many homogeneous polynomials of
the same degree `d + 1` in `2 d + 2` variables, put `F a = ∑ a j • P j`, and let `χ` be a smooth
function of the coefficients that vanishes near every `a` for which the gradient of `F a` has a zero
other than the origin. There is a smooth form on the product of the space of coefficients with
projective space whose value on images of vectors `(e j, v j)` at `(a, [x])` is `χ a` times the
period lift of `F a` at `x` on the `v j`. -/
@[blueprint "nl_cutoff_period_form"]
theorem exists_cutoff_periodForm (hk : k + 1 = 2 * d) (P : J → MvPolynomial (Fin (k + 1 + 2)) ℂ)
    (hP : ∀ j, (P j).IsHomogeneous (d + 1)) (χ : (J → ℂ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ a ∈ tsupport χ, ∀ x : Fin (k + 1 + 2) → ℂ, x ≠ 0 →
      ∃ i, eval x (pderiv i (∑ j, a j • P j)) ≠ 0) :
    ∃ W : SmoothForm (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ))
        ((J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ)) ℂ (k + 1),
      ∀ (a : J → ℂ) (x : puncturedSpace (Fin (k + 1 + 2) → ℂ))
        (e : Fin (k + 1) → J → ℂ) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ),
        W.val (a, mkNonzero ℂ (k + 1 + 1) x)
            (fun j => (e j, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
              (mkNonzero ℂ (k + 1 + 1)) x (v j))) =
          χ a • periodLift (∑ j, a j • P j) (x : Fin (k + 1 + 2) → ℂ) v := by
  have hhom (a : J → ℂ) : (∑ j, a j • P j).IsHomogeneous (d + 1) :=
    IsHomogeneous.sum _ _ _ fun j _ => by
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin (k + 1 + 2)) (a j)).mul (hP j)
  obtain ⟨Θ, hΘ⟩ := exists_smoothForm_prod_punctured _ (contDiffAt_cutoff_periodLift P χ hχ hs)
  have hΘ' (a : J → ℂ) (x : puncturedSpace (Fin (k + 1 + 2) → ℂ))
      (w : Fin (k + 1) → (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) :
      Θ.val (a, x) w = χ a • periodLift (∑ j, a j • P j) (x : Fin (k + 1 + 2) → ℂ)
        (fun j => (w j).2) := (hΘ a x w).trans rfl
  let f : (J → ℂ) × puncturedSpace (Fin (k + 1 + 2) → ℂ) →
      (J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ) := Prod.map id (mkNonzero ℂ (k + 1 + 1))
  have hsub : Manifold.IsSubmersion (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 2) → ℂ))
      (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) ∞ f :=
    Manifold.IsSubmersion.prodMap Manifold.IsSubmersion.id (isSubmersion_mkNonzero ℂ (k + 1 + 1))
  have hsurj : Function.Surjective f :=
    Function.surjective_id.prodMap (surjective_mkNonzero ℂ (k + 1 + 1))
  have hmk (x : puncturedSpace (Fin (k + 1 + 2) → ℂ)) :
      MDifferentiableAt 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
        (mkNonzero ℂ (k + 1 + 1)) x :=
    ((contMDiff_mkNonzero ℂ (k + 1 + 1) ∞) x).mdifferentiableAt (by simp)
  have hdf (a : J → ℂ) (x : puncturedSpace (Fin (k + 1 + 2) → ℂ))
      (w : (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) :
      mfderiv (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 2) → ℂ))
        (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) f (a, x) w =
      (w.1, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
        (mkNonzero ℂ (k + 1 + 1)) x w.2) := by
    have h := HasMFDerivAt.prodMap (p := (a, x)) (hasMFDerivAt_id (I := 𝓘(ℝ, J → ℂ)) a)
      (hmk x).hasMFDerivAt
    refine (congrArg (fun L : ((J → ℂ) × (Fin (k + 1 + 2) → ℂ)) →L[ℝ]
      ((J → ℂ) × (Fin (k + 1 + 1) → ℂ)) => L w) h.mfderiv).trans ?_
    exact Prod.ext (congrArg (fun L : (J → ℂ) →L[ℝ] (J → ℂ) => L w.1) mfderiv_id) rfl
  -- the scalar maps on the fibres
  let σ (c : ℂˣ) (q : (J → ℂ) × puncturedSpace (Fin (k + 1 + 2) → ℂ)) :
      (J → ℂ) × puncturedSpace (Fin (k + 1 + 2) → ℂ) := (q.1, c • q.2)
  have hsm (c : ℂˣ) : ContMDiff 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) ∞
      (fun x : puncturedSpace (Fin (k + 1 + 2) → ℂ) => c • x) := by
    refine contMDiff_opens_of_val ?_
    have h : ContDiff ℝ ∞ (fun x : Fin (k + 1 + 2) → ℂ => (c : ℂ) • x) := contDiff_const_smul _
    exact h.contMDiff.comp contMDiff_subtypeVal
  have hdsm (c : ℂˣ) (x : puncturedSpace (Fin (k + 1 + 2) → ℂ)) (v : Fin (k + 1 + 2) → ℂ) :
      mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 2) → ℂ)
        (fun x : puncturedSpace (Fin (k + 1 + 2) → ℂ) => c • x) x v = (c : ℂ) • v := by
    have hc : Subtype.val ∘ (fun x : puncturedSpace (Fin (k + 1 + 2) → ℂ) => c • x) =ᶠ[𝓝 x]
        (fun x : Fin (k + 1 + 2) → ℂ => (c : ℂ) • x) ∘ Subtype.val :=
      Filter.Eventually.of_forall fun _ => rfl
    refine (mfderiv_apply_of_subtypeVal_comp_eventuallyEq hc v).trans ?_
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : (Fin (k + 1 + 2) → ℂ) →L[ℝ] (Fin (k + 1 + 2) → ℂ) => L v)
      (((c : ℂ) • ContinuousLinearMap.id ℝ (Fin (k + 1 + 2) → ℂ)).hasFDerivAt.fderiv)
  have hσ (c : ℂˣ) : ContMDiff (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 2) → ℂ))
      (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 2) → ℂ)) ∞ (σ c) :=
    contMDiff_fst.prodMk ((hsm c).comp contMDiff_snd)
  have hdσ (c : ℂˣ) (a : J → ℂ) (x : puncturedSpace (Fin (k + 1 + 2) → ℂ))
      (w : (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) :
      mfderiv (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 2) → ℂ))
        (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 2) → ℂ)) (σ c) (a, x) w = (w.1, (c : ℂ) • w.2) := by
    have h := HasMFDerivAt.prodMap (p := (a, x)) (hasMFDerivAt_id (I := 𝓘(ℝ, J → ℂ)) a)
      (((hsm c) x).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (congrArg (fun L : ((J → ℂ) × (Fin (k + 1 + 2) → ℂ)) →L[ℝ]
      ((J → ℂ) × (Fin (k + 1 + 2) → ℂ)) => L w) h.mfderiv).trans ?_
    exact Prod.ext (congrArg (fun L : (J → ℂ) →L[ℝ] (J → ℂ) => L w.1) mfderiv_id)
      (hdsm c x w.2)
  have hgrad (a : J → ℂ) (ha : χ a ≠ 0) (x : puncturedSpace (Fin (k + 1 + 2) → ℂ)) :
      ∃ i, eval (x : Fin (k + 1 + 2) → ℂ) (pderiv i (∑ j, a j • P j)) ≠ 0 :=
    hs a (subset_tsupport χ ha) x (mem_puncturedSpace.1 x.2)
  have hbasic : RoughForm.IsBasic (V := ℂ)
      (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) f Θ.val := by
    refine RoughForm.isBasic_of_mpullback_eq (σ := σ)
      (hsub.contMDiff.mdifferentiable (by simp))
      (fun c => (hσ c).mdifferentiable (by simp)) (fun c => ?_) (fun p q hpq => ?_)
      (fun p v j hj => ?_) (fun c => ?_)
    · funext p
      refine Prod.ext rfl ?_
      change mkNonzero ℂ (k + 1 + 1) (c • p.2) = mkNonzero ℂ (k + 1 + 1) p.2
      rw [mkNonzero_apply, mkNonzero_apply]
      exact (mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨c, rfl⟩
    · obtain ⟨a, x⟩ := p
      obtain ⟨b, y⟩ := q
      have h1 : a = b := congrArg Prod.fst hpq
      have h2 : mkNonzero ℂ (k + 1 + 1) x = mkNonzero ℂ (k + 1 + 1) y := congrArg Prod.snd hpq
      rw [mkNonzero_apply, mkNonzero_apply] at h2
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℂ _ _ _ _).mp h2.symm
      exact Or.inr ⟨c, Prod.ext h1 (Subtype.ext hc)⟩
    · obtain ⟨a, x⟩ := p
      refine (hΘ' a x v).trans ?_
      by_cases ha : χ a = 0
      · rw [ha, zero_smul]
      have h1 := congrArg Prod.snd ((hdf a x (v j)).symm.trans hj)
      have h2 : mfderivMk (x : Fin (k + 1 + 2) → ℂ) (v j).2 = 0 :=
        (mfderiv_mkNonzero_apply x _).symm.trans h1
      have h3 : (v j).2 ∈ (mfderivMk (𝕜 := ℂ) (x : Fin (k + 1 + 2) → ℂ)).ker := h2
      rw [ker_mfderivMk (mem_puncturedSpace.1 x.2), Submodule.mem_span_singleton] at h3
      obtain ⟨c, hc⟩ := h3
      rw [periodLift_eq_zero_of_smul_self (hhom a) _ (hgrad a ha x) _ j c hc.symm, smul_zero]
    · funext p
      obtain ⟨a, x⟩ := p
      ext v
      refine (mpullback_apply (σ c) Θ.val (a, x) v).trans ?_
      refine (hΘ' a (c • x) _).trans (Eq.trans ?_ (hΘ' a x v).symm)
      by_cases ha : χ a = 0
      · rw [ha, zero_smul, zero_smul]
      refine congrArg (χ a • ·) (Eq.trans ?_
        (periodLift_smul hk (hhom a) c.ne_zero _ (hgrad a ha x) fun j => (v j).2))
      exact congrArg (periodLift _ _) (funext fun j => congrArg Prod.snd (hdσ c a x (v j)))
  obtain ⟨W, hW⟩ := (hsub.exists_smoothForm_mpullback_eq_iff hsurj).mpr hbasic
  refine ⟨W, fun a x e v => ?_⟩
  have h := congrArg (fun η : SmoothForm _ _ ℂ (k + 1) => η.val (a, x) (fun j => (e j, v j))) hW
  simp only [SmoothForm.coe_mpullback] at h
  refine Eq.trans ?_ (((mpullback_apply f W.val (a, x) _).symm.trans h).trans (hΘ' a x _))
  exact congrArg (W.val (a, mkNonzero ℂ (k + 1 + 1) x)) (funext fun j => (hdf a x (e j, v j)).symm)

end HodgeAtoms
