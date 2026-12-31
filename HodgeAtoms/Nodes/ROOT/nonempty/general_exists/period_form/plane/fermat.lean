module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The vector `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
local notation "emb(" y ")" => (![y 0, -y 0, y 1, -y 1, y 2, -y 2] : Fin 6 → ℂ)

/-- The vector `(y₀, y₀, y₁, y₁, y₂, y₂)`. -/
local notation "sym(" y ")" => (![y 0, y 0, y 1, y 1, y 2, y 2] : Fin 6 → ℂ)

/-- The Fermat cubic in six variables. -/
local notation "F₀" => (∑ i, X i ^ 3 : MvPolynomial (Fin 6) ℂ)

/-- The Fermat cubic is homogeneous of degree three. -/
theorem fermatCubic_isHomogeneous : (F₀).IsHomogeneous (2 + 1) :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℂ i).pow 3

/-- The partial derivatives of the Fermat cubic. -/
theorem eval_pderiv_fermatCubic (x : Fin 6 → ℂ) (i : Fin 6) :
    eval x (pderiv i F₀) = 3 * x i ^ 2 := by
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · simp [Derivation.leibniz_pow]
  · intro j _ hj
    simp [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne hj]
  · simp

/-- The gradient of the Fermat cubic is zero only at the origin. -/
theorem exists_pderiv_fermatCubic_ne {x : Fin 6 → ℂ} (hx : x ≠ 0) :
    ∃ i, eval x (pderiv i F₀) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨i, ?_⟩
  rw [eval_pderiv_fermatCubic]
  simpa using hi

/-- The dual vector of the Fermat cubic at the point `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
theorem dualVector_fermatCubic_emb (y : Fin 3 → ℂ) :
    dualVector F₀ emb(y) =
      ((6 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ • sym((fun i => star (y i) ^ 2)) := by
  have hs : (∑ j, ‖eval emb(y) (pderiv j F₀)‖ ^ 2 : ℝ) = 3 * (6 * ∑ i, ‖y i‖ ^ 4) := by
    simp only [eval_pderiv_fermatCubic]
    simp only [norm_mul, norm_pow, Fin.sum_univ_six, Fin.sum_univ_three]
    simp
    ring
  funext i
  rw [dualVector_apply, hs, eval_pderiv_fermatCubic]
  push_cast
  fin_cases i <;> simp <;> ring

/-- The inverse of a positive multiple of the sum of the `‖yᵢ + r eᵢ‖⁴` is differentiable in `r` at
`0`, for `y ≠ 0`. -/
theorem differentiableAt_inv_sum_norm_pow {y : Fin 3 → ℂ} (hy : y ≠ 0) (e : Fin 3 → ℂ) {b : ℝ}
    (hb : b ≠ 0) :
    DifferentiableAt ℝ (fun r : ℝ => ((b * ∑ i, ‖y i + r * e i‖ ^ 4 : ℝ) : ℂ)⁻¹) 0 := by
  have hT : (∑ i, ‖y i‖ ^ 4 : ℝ) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (Finset.sum_pos' (fun j _ => by positivity)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 4⟩).ne'
  have h4 (i : Fin 3) : DifferentiableAt ℝ (fun r : ℝ => ‖y i + r * e i‖ ^ 4) 0 := by
    have hc : DifferentiableAt ℝ (fun r : ℝ => y i + r * e i) 0 :=
      ((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).mul_const (e i)).const_add (y i)
    refine ((hc.norm_sq ℝ).pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.pow_apply]
    ring
  have hs : DifferentiableAt ℝ (fun r : ℝ => (b * ∑ i, ‖y i + r * e i‖ ^ 4 : ℝ)) 0 :=
    (DifferentiableAt.fun_sum fun i _ => h4 i).const_mul b
  refine DifferentiableAt.fun_inv (Complex.ofRealCLM.differentiableAt.comp 0 hs) ?_
  refine Complex.ofReal_ne_zero.mpr ?_
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using mul_ne_zero hb hT

/-- The vector `(y₀, -y₀, y₁, -y₁, y₂, -y₂)` is zero only for `y = 0`. -/
theorem planeVector_ne_zero {y : Fin 3 → ℂ} (hy : y ≠ 0) : emb(y) ≠ 0 := by
  intro h
  refine hy (funext fun i => ?_)
  fin_cases i
  · simpa using congrFun h 0
  · simpa using congrFun h 2
  · simpa using congrFun h 4

/-- The curve `r ↦ (y₀ + r e₀, -(y₀ + r e₀), …)` has derivative `(e₀, -e₀, e₁, -e₁, e₂, -e₂)`. -/
theorem hasDerivAt_planeVector (y e : Fin 3 → ℂ) :
    HasDerivAt (fun r : ℝ => emb((fun i => y i + r * e i))) emb(e) 0 := by
  have hcoord (i : Fin 3) : HasDerivAt (fun r : ℝ => y i + r * e i) (e i) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (e i)).const_add (y i)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hcoord 0
  · exact (hcoord 0).neg
  · exact hcoord 1
  · exact (hcoord 1).neg
  · exact hcoord 2
  · exact (hcoord 2).neg

/-- Along the space of the vectors `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`, the derivative of the field of dual
vectors of the Fermat cubic is, up to a multiple of the dual vector, given by the products
`conj (yᵢ eᵢ)`. -/
@[blueprint "nl_fermat_dual_vector_plane"]
theorem fderiv_dualVector_fermatCubic_emb {y : Fin 3 → ℂ} (hy : y ≠ 0) (e : Fin 3 → ℂ) :
    ∃ c : ℂ, fderiv ℝ (dualVector F₀) emb(y) emb(e) =
      ((3 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ • sym((fun i => star (y i) * star (e i))) +
        c • sym((fun i => star (y i) ^ 2)) := by
  have hx := planeVector_ne_zero hy
  -- the curve in the space of these vectors
  have hcoord (i : Fin 3) : HasDerivAt (fun r : ℝ => y i + r * e i) (e i) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (e i)).const_add (y i)
  have hcurve := hasDerivAt_planeVector y e
  have hD : HasFDerivAt (dualVector F₀) (fderiv ℝ (dualVector F₀) emb(y))
      emb((fun i => y i + ((0 : ℝ) : ℂ) * e i)) := by
    have h : emb((fun i => y i + ((0 : ℝ) : ℂ) * e i)) = emb(y) := by simp
    rw [h]
    exact ((contDiffAt_dualVector (m := 1) _ _
      (exists_pderiv_fermatCubic_ne hx)).differentiableAt (by simp)).hasFDerivAt
  have h1 := hD.comp_hasDerivAt (0 : ℝ) hcurve
  -- the scalar factor
  have hμ := differentiableAt_inv_sum_norm_pow hy e (b := 6) (by norm_num)
  -- the vector factor
  have hstar (i : Fin 3) : HasDerivAt (fun r : ℝ => star (y i + r * e i) ^ 2)
      (2 * (star (y i) * star (e i))) 0 := by
    have h := (hcoord i).star.fun_pow 2
    refine h.congr_deriv ?_
    simp
    ring
  have hvec : HasDerivAt (fun r : ℝ => sym((fun i => star (y i + r * e i) ^ 2)))
      ((2 : ℂ) • sym((fun i => star (y i) * star (e i)))) 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hstar 0
    · simpa using hstar 0
    · simpa using hstar 1
    · simpa using hstar 1
    · simpa using hstar 2
    · simpa using hstar 2
  have h2 := hμ.hasDerivAt.fun_smul hvec
  have hfun : (dualVector F₀ ∘ fun r : ℝ => emb((fun i => y i + r * e i))) = fun r : ℝ =>
      ((6 * ∑ i, ‖y i + r * e i‖ ^ 4 : ℝ) : ℂ)⁻¹ • sym((fun i => star (y i + r * e i) ^ 2)) :=
    funext fun r => dualVector_fermatCubic_emb (fun i => y i + r * e i)
  rw [hfun] at h1
  refine ⟨deriv (fun r : ℝ => ((6 * ∑ i, ‖y i + r * e i‖ ^ 4 : ℝ) : ℂ)⁻¹) 0,
    (h1.unique h2).trans ?_⟩
  congr 1
  · rw [smul_smul]
    congr 1
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    push_cast
    rw [mul_inv, mul_inv]
    ring
  · congr 1
    simp

end HodgeAtoms
