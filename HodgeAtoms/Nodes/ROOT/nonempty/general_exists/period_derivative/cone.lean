module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.family_ext_deriv
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.lift_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

public section

open MvPolynomial TauCeti Projectivization Filter Topology
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- The projection from a vector space to its projective space, with a fixed value at zero, is smooth
away from zero and has the derivative of the projection of the punctured space. -/
theorem exists_extension_mkNonzero (n : ℕ) :
    ∃ π : (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ),
      ∀ x : puncturedSpace (Fin (n + 1) → ℂ), π x = mkNonzero ℂ n x ∧
        ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ π x ∧
        ∀ v : Fin (n + 1) → ℂ, mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) π x v =
          mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) x v := by
  classical
  let e : puncturedSpace (Fin (n + 1) → ℂ) := ⟨Pi.single 0 1, mem_puncturedSpace.2 (by simp)⟩
  let π : (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) := fun y =>
    if h : y ∈ puncturedSpace (Fin (n + 1) → ℂ) then mkNonzero ℂ n ⟨y, h⟩ else mkNonzero ℂ n e
  have hπ : (fun x : puncturedSpace (Fin (n + 1) → ℂ) => π x) = mkNonzero ℂ n :=
    funext fun x => dite_eq_left x.2
  refine ⟨π, fun x => ⟨congrFun hπ x, ?_⟩⟩
  have hs : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ π x := by
    refine contMDiffAt_subtype_iff.mp ?_
    rw [hπ]
    exact contMDiff_mkNonzero ℂ n ∞ x
  refine ⟨hs, fun v => ?_⟩
  have h1 : mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (π ∘ (Subtype.val : puncturedSpace (Fin (n + 1) → ℂ) → _)) x =
      (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) π x).comp
        (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) Subtype.val x) :=
    mfderiv_comp x (hs.mdifferentiableAt (by simp))
      (contMDiff_subtypeVal.mdifferentiableAt (n := 1) (by simp))
  have h2 : mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) x =
      mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (π ∘ (Subtype.val : puncturedSpace (Fin (n + 1) → ℂ) → _)) x := by rw [← hπ]; rfl
  rw [h2, h1]
  exact congrArg (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) π x)
    (Manifold.mfderiv_subtype_val_apply x v).symm

/-- **The exterior derivative of the family of period forms, on the cone.** Let `W` be a form on the
product of the coefficient space and projective space whose pullback to the cone is, near `a₀`, the
period lift of the polynomial with coefficients `a`. -/
@[blueprint "nl_family_period_form_ext_deriv"]
theorem mextDeriv_family_periodForm_apply {J : Type*} [Fintype J] {k : ℕ}
    (P : J → MvPolynomial (Fin (k + 1 + 2)) ℂ)
    (W : SmoothForm (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ))
      ((J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ)) ℂ (k + 1)) (a₀ : J → ℂ)
    (hW : ∀ᶠ a in 𝓝 a₀, ∀ (x : puncturedSpace (Fin (k + 1 + 2) → ℂ))
        (e : Fin (k + 1) → J → ℂ) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ),
        W.val (a, mkNonzero ℂ (k + 1 + 1) x)
            (fun j => (e j, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
              (mkNonzero ℂ (k + 1 + 1)) x (v j))) =
          periodLift (∑ j, a j • P j) (x : Fin (k + 1 + 2) → ℂ) v)
    (x : puncturedSpace (Fin (k + 1 + 2) → ℂ))
    (hx : ∃ i, eval (x : Fin (k + 1 + 2) → ℂ) (pderiv i (∑ j, a₀ j • P j)) ≠ 0)
    (D : J → ℂ) (w : Fin (k + 1 + 2) → ℂ) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
    ∃ d : ℂ, HasDerivAt (fun t : ℝ => periodLift (∑ j, (a₀ + t • D) j • P j)
        (x : Fin (k + 1 + 2) → ℂ) v) d 0 ∧
      mextDeriv W.val (a₀, mkNonzero ℂ (k + 1 + 1) x) (Matrix.vecCons
          (D, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
            (mkNonzero ℂ (k + 1 + 1)) x w)
          (fun j => (0, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
            (mkNonzero ℂ (k + 1 + 1)) x (v j)))) =
        d + extDeriv (periodLift (∑ j, a₀ j • P j)) (x : Fin (k + 1 + 2) → ℂ)
          (Matrix.vecCons w v) := by
  obtain ⟨π, hπ⟩ := exists_extension_mkNonzero (k + 1 + 1)
  let ρ : (J → ℂ) × (Fin (k + 1 + 2) → ℂ) → (Fin (k + 1 + 2) → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
    fun q => periodLift (∑ j, q.1 j • P j) q.2
  have hρ : DifferentiableAt ℝ ρ (a₀, (x : Fin (k + 1 + 2) → ℂ)) :=
    (contDiffAt_periodLift_param (fun a : J → ℂ => ∑ j, a j • P j) (a₀, (x : Fin (k + 1 + 2) → ℂ))
      (fun i => (contDiff_eval_pderiv_sum P i).contDiffAt) hx).differentiableAt (by simp)
  let f : (J → ℂ) × (Fin (k + 1 + 2) → ℂ) → (J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ) :=
    fun q => (q.1, π q.2)
  have hfs (q : (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) (hq : q.2 ∈ puncturedSpace (Fin (k + 1 + 2) → ℂ)) :
      ContMDiffAt 𝓘(ℝ, (J → ℂ) × (Fin (k + 1 + 2) → ℂ))
        (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) ∞ f q := by
    refine contDiff_fst.contMDiff.contMDiffAt.prodMk ?_
    exact ((hπ ⟨q.2, hq⟩).2.1).comp q contDiff_snd.contMDiff.contMDiffAt
  have hfd (q : (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) (hq : q.2 ∈ puncturedSpace (Fin (k + 1 + 2) → ℂ))
      (u : (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) :
      mfderiv 𝓘(ℝ, (J → ℂ) × (Fin (k + 1 + 2) → ℂ))
        (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) f q u =
      (u.1, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
        (mkNonzero ℂ (k + 1 + 1)) ⟨q.2, hq⟩ u.2) := by
    have h1 : mfderiv 𝓘(ℝ, (J → ℂ) × (Fin (k + 1 + 2) → ℂ))
        (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) f q =
        (mfderiv 𝓘(ℝ, (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) 𝓘(ℝ, J → ℂ) Prod.fst q).prod
          (mfderiv 𝓘(ℝ, (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
            (π ∘ Prod.snd) q) :=
      mfderiv_prodMk differentiableAt_fst.mdifferentiableAt
        ((((hπ ⟨q.2, hq⟩).2.1).comp q contDiff_snd.contMDiff.contMDiffAt).mdifferentiableAt
          (by simp))
    have h2 : mfderiv 𝓘(ℝ, (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
        (π ∘ Prod.snd) q =
        (mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) π q.2).comp
          (mfderiv 𝓘(ℝ, (J → ℂ) × (Fin (k + 1 + 2) → ℂ)) 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) Prod.snd q) :=
      mfderiv_comp q ((hπ ⟨q.2, hq⟩).2.1.mdifferentiableAt (by simp))
        differentiableAt_snd.mdifferentiableAt
    rw [h1, h2, mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fst, fderiv_snd]
    exact Prod.ext rfl ((hπ ⟨q.2, hq⟩).2.2 u.2)
  have hnear : ∀ᶠ q : (J → ℂ) × (Fin (k + 1 + 2) → ℂ) in 𝓝 (a₀, (x : Fin (k + 1 + 2) → ℂ)),
      ∀ u : Fin (k + 1) → (J → ℂ) × (Fin (k + 1 + 2) → ℂ),
        W.val (f q) (fun j => mfderiv 𝓘(ℝ, (J → ℂ) × (Fin (k + 1 + 2) → ℂ))
          (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) f q (u j)) =
        (ρ q).compContinuousLinearMap (ContinuousLinearMap.snd ℝ (J → ℂ) (Fin (k + 1 + 2) → ℂ)) u := by
    have h1 := (continuous_fst.tendsto (a₀, (x : Fin (k + 1 + 2) → ℂ))).eventually hW
    have h2 := (continuous_snd.tendsto (a₀, (x : Fin (k + 1 + 2) → ℂ))).eventually
      ((puncturedSpace (Fin (k + 1 + 2) → ℂ)).isOpen.mem_nhds x.2)
    filter_upwards [h1, h2] with q hq1 hq2 u
    refine Eq.trans ?_ (hq1 ⟨q.2, hq2⟩ (fun j => (u j).1) (fun j => (u j).2))
    refine (congrArg (W.val (f q)) (funext fun j => hfd q hq2 (u j))).trans ?_
    exact congrArg (fun p : (J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ) =>
      (W.val p : ((J → ℂ) × (Fin (k + 1 + 1) → ℂ)) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
        (fun j => ((u j).1, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
          (mkNonzero ℂ (k + 1 + 1)) ⟨q.2, hq2⟩ (u j).2)))
      (congrArg (Prod.mk q.1) (hπ ⟨q.2, hq2⟩).1)
  have key := mextDeriv_apply_of_lift W (hfs (a₀, x) x.2 |>.of_le (by simp)) _ hnear
    (Matrix.vecCons (D, w) (fun j => (0, v j)))
  refine ⟨fderiv ℝ ρ (a₀, (x : Fin (k + 1 + 2) → ℂ)) (D, 0) v, ?_, ?_⟩
  · have hline : HasDerivAt (fun t : ℝ => ((a₀ + t • D, (x : Fin (k + 1 + 2) → ℂ)) :
        (J → ℂ) × (Fin (k + 1 + 2) → ℂ))) (D, 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => a₀ + t • D) D 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add a₀
      exact h1.prodMk (hasDerivAt_const 0 _)
    have h2 : HasFDerivAt ρ (fderiv ℝ ρ (a₀, (x : Fin (k + 1 + 2) → ℂ)))
        ((fun t : ℝ => ((a₀ + t • D, (x : Fin (k + 1 + 2) → ℂ)) :
          (J → ℂ) × (Fin (k + 1 + 2) → ℂ))) 0) := by
      simpa using hρ.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) hline
    exact ((ContinuousAlternatingMap.apply ℝ (Fin (k + 1 + 2) → ℂ) ℂ v).hasFDerivAt
      (x := ρ (a₀ + (0 : ℝ) • D, (x : Fin (k + 1 + 2) → ℂ)))).comp_hasDerivAt (0 : ℝ) h3
  · refine Eq.trans ?_ (key.trans (extDeriv_family_apply ρ a₀ _ hρ D w v))
    refine Eq.trans ?_ (congrArg (mextDeriv W.val (f (a₀, (x : Fin (k + 1 + 2) → ℂ))))
      (funext fun j => hfd (a₀, x) x.2 _)).symm
    refine (congrArg (fun p : (J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ) =>
      (mextDeriv W.val p : ((J → ℂ) × (Fin (k + 1 + 1) → ℂ)) [⋀^Fin (k + 1 + 1)]→L[ℝ] ℂ)
        (Matrix.vecCons (D, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
            (mkNonzero ℂ (k + 1 + 1)) x w)
          (fun j => (0, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
            (mkNonzero ℂ (k + 1 + 1)) x (v j)))))
      (congrArg (Prod.mk a₀) (hπ x).1)).symm.trans ?_
    refine congrArg (mextDeriv W.val (f (a₀, (x : Fin (k + 1 + 2) → ℂ)))) (funext fun j => ?_)
    exact Fin.cases rfl (fun i => rfl) j

end HodgeAtoms
