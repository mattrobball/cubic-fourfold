module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.determinants
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.fermat
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.normal_derivative
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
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

/-- One term of the formula for the period lift of the Fermat cubic on the space of the vectors
`(y₀, -y₀, y₁, -y₁, y₂, -y₂)`, written with determinants of size three. -/
theorem complexDetForm_fermatCubic_term {y : Fin 3 → ℂ} (hy : y ≠ 0) (p z a b : Fin 3 → ℂ) :
    complexDetForm 6 ![fderiv ℝ (dualVector F₀) emb(y) emb(z), dualVector F₀ emb(y), emb(y),
        sym(p), emb(a), emb(b)] =
      -4 * ((3 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ ^ 2 *
        (complexDetForm 3 ![fun i => star (y i) * star (z i), fun i => star (y i) ^ 2, p] *
          complexDetForm 3 ![y, a, b]) := by
  obtain ⟨c, hc⟩ := fderiv_dualVector_fermatCubic_emb hy z
  set τ : ℂ := ((3 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ with hτ
  have h6 : ((6 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ = τ / 2 := by
    rw [hτ]
    push_cast
    rw [mul_inv, mul_inv]
    ring
  have h1 : fderiv ℝ (dualVector F₀) emb(y) emb(z) =
      sym((fun i => τ * (star (y i) * star (z i)) + c * star (y i) ^ 2)) := by
    rw [hc]
    funext i
    fin_cases i <;> simp
  have h2 : dualVector F₀ emb(y) = sym((fun i => τ / 2 * star (y i) ^ 2)) := by
    rw [dualVector_fermatCubic_emb, h6]
    funext i
    fin_cases i <;> simp
  rw [h1, h2]
  refine (complexDetForm_sym_emb (fun i => τ * (star (y i) * star (z i)) + c * star (y i) ^ 2)
    (fun i => τ / 2 * star (y i) ^ 2) p y a b).trans ?_
  simp only [complexDetForm_three]
  ring

/-- The value of the period lift of the Fermat cubic at a point of the space of the vectors
`(y₀, -y₀, y₁, -y₁, y₂, -y₂)`, on three vectors of this space and one vector
`(p₀, p₀, p₁, p₁, p₂, p₂)`. -/
theorem periodLift_fermatCubic_emb {y : Fin 3 → ℂ} (hy : y ≠ 0) (p z₀ z₁ z₂ : Fin 3 → ℂ) :
    periodLift (n := 4) F₀ emb(y) ![sym(p), emb(z₀), emb(z₁), emb(z₂)] =
      4 * ((3 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ ^ 2 *
        (complexDetForm 3 ![fun i => star (y i) * star (z₀ i), fun i => star (y i) ^ 2, p] *
            complexDetForm 3 ![y, z₁, z₂] -
          complexDetForm 3 ![fun i => star (y i) * star (z₁ i), fun i => star (y i) ^ 2, p] *
            complexDetForm 3 ![y, z₀, z₂] +
          complexDetForm 3 ![fun i => star (y i) * star (z₂ i), fun i => star (y i) ^ 2, p] *
            complexDetForm 3 ![y, z₀, z₁]) := by
  have r0 : (0 : Fin 4).removeNth ![sym(p), emb(z₀), emb(z₁), emb(z₂)] =
      ![emb(z₀), emb(z₁), emb(z₂)] := by ext i : 1; fin_cases i <;> rfl
  have r1 : (1 : Fin 4).removeNth ![sym(p), emb(z₀), emb(z₁), emb(z₂)] =
      ![sym(p), emb(z₁), emb(z₂)] := by ext i : 1; fin_cases i <;> rfl
  have r2 : (2 : Fin 4).removeNth ![sym(p), emb(z₀), emb(z₁), emb(z₂)] =
      ![sym(p), emb(z₀), emb(z₂)] := by ext i : 1; fin_cases i <;> rfl
  have r3 : (3 : Fin 4).removeNth ![sym(p), emb(z₀), emb(z₁), emb(z₂)] =
      ![sym(p), emb(z₀), emb(z₁)] := by ext i : 1; fin_cases i <;> rfl
  have hfirst (c : Fin 6 → ℂ) : complexDetForm 6
      (vecCons c (vecCons emb(y) ![sym(p), emb(z₀), emb(z₁), emb(z₂)])) = 0 := by
    refine complexDetForm_eq_zero_of_four (s := ![1, 3, 4, 5]) (by decide)
      (q := ![y, z₀, z₁, z₂]) fun i => ?_
    fin_cases i <;> rfl
  have hzero (c c' : Fin 6 → ℂ) : complexDetForm 6
      (vecCons c (vecCons c' (vecCons emb(y) ![emb(z₀), emb(z₁), emb(z₂)]))) = 0 := by
    refine complexDetForm_eq_zero_of_four (s := ![2, 3, 4, 5]) (by decide)
      (q := ![y, z₀, z₁, z₂]) fun i => ?_
    fin_cases i <;> rfl
  refine (periodLift_apply (k := 3) fermatCubic_isHomogeneous _
    (exists_pderiv_fermatCubic_ne (planeVector_ne_zero hy)) _).trans ?_
  refine (congrArg₂ (· + ·) (hfirst _) (Fin.sum_univ_four _)).trans ?_
  rw [r0, r1, r2, r3]
  refine (zero_add _).trans ?_
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· * ·) rfl (hzero _ _))
    (congrArg₂ (· * ·) rfl (complexDetForm_fermatCubic_term hy p z₀ z₁ z₂)))
    (congrArg₂ (· * ·) rfl (complexDetForm_fermatCubic_term hy p z₁ z₀ z₂)))
    (congrArg₂ (· * ·) rfl (complexDetForm_fermatCubic_term hy p z₂ z₀ z₁))).trans ?_
  norm_num
  ring

/-- Along `y + r a`, the determinant of `conj (y z)`, `conj y²` and a multiple of the value of
`conj y²` at `r = 0` has derivative the product of `conj (y₀ y₁ y₂)` and the conjugate of the
determinant of `z`, `a`, `y`. -/
theorem hasDerivAt_det_conj (y a z : Fin 3 → ℂ) (c : ℂ) :
    HasDerivAt (fun r : ℝ => complexDetForm 3 ![fun i => star (y i + r * a i) * star (z i),
        fun i => star (y i + r * a i) ^ 2, fun i => c * star (y i) ^ 2])
      (2 * c * star (y 0 * y 1 * y 2) * star (complexDetForm 3 ![z, a, y])) 0 := by
  have h (i : Fin 3) : HasDerivAt (fun r : ℝ => star (y i + r * a i)) (star (a i)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => y i + r * a i) (a i) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (a i)).const_add (y i)
    exact h1.star
  simp only [complexDetForm_three]
  have m (i j k : Fin 3) := ((((h i).mul_const (star (z i))).fun_mul ((h j).fun_pow 2)).mul_const
    (c * star (y k) ^ 2))
  refine (((((m 0 1 2).fun_sub (m 0 2 1)).fun_sub (m 1 0 2)).fun_add (m 1 2 0)).fun_add
    (m 2 0 1)).fun_sub (m 2 1 0) |>.congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_mul, add_zero, star_mul', star_sub, star_add]
  norm_num
  ring

/-- The derivative, in the direction of a vector `(a₀, -a₀, a₁, -a₁, a₂, -a₂)`, of the period lift of
the Fermat cubic on a multiple of the dual vector and three vectors of the same space. -/
@[blueprint "nl_fermat_period_tangent_derivative"]
theorem fderiv_periodLift_fermatCubic_tangent {y : Fin 3 → ℂ} (hy : y ≠ 0) (c : ℂ)
    (a z₀ z₁ z₂ : Fin 3 → ℂ) :
    fderiv ℝ (fun x => periodLift (n := 4) F₀ x
        ![sym((fun i => c * star (y i) ^ 2)), emb(z₀), emb(z₁), emb(z₂)]) emb(y) emb(a) =
      8 * ((3 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ ^ 2 * c * star (y 0 * y 1 * y 2) *
        (star (complexDetForm 3 ![z₀, a, y]) * complexDetForm 3 ![y, z₁, z₂] -
          star (complexDetForm 3 ![z₁, a, y]) * complexDetForm 3 ![y, z₀, z₂] +
          star (complexDetForm 3 ![z₂, a, y]) * complexDetForm 3 ![y, z₀, z₁]) := by
  have hx := planeVector_ne_zero hy
  have hcurve := hasDerivAt_planeVector y a
  have h0 : emb((fun i => y i + ((0 : ℝ) : ℂ) * a i)) = emb(y) := by simp
  have hτ := (differentiableAt_inv_sum_norm_pow hy a (b := 3) (by norm_num)).hasDerivAt.fun_pow 2
  -- the determinants with two arguments in the space
  have hE (b b' : Fin 3 → ℂ) : DifferentiableAt ℝ
      (fun r : ℝ => complexDetForm 3 ![fun i => y i + r * a i, b, b']) 0 := by
    have h (i : Fin 3) : DifferentiableAt ℝ (fun r : ℝ => y i + r * a i) 0 :=
      ((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).mul_const (a i)).const_add (y i)
    simp only [complexDetForm_three]
    have := h 0
    have := h 1
    have := h 2
    fun_prop
  have hB (z b b' : Fin 3 → ℂ) := (hasDerivAt_det_conj y a z c).fun_mul (hE b b').hasDerivAt
  have hsum := (hτ.const_mul 4).fun_mul
    (((hB z₀ z₁ z₂).fun_sub (hB z₁ z₀ z₂)).fun_add (hB z₂ z₀ z₁))
  have hne : ∀ᶠ r : ℝ in nhds 0, (fun i => y i + r * a i) ≠ 0 := by
    have h : ContinuousAt (fun r : ℝ => fun i => y i + r * a i) 0 := by fun_prop
    refine h.eventually_ne ?_
    simpa using hy
  have hval := hsum.congr_of_eventuallyEq (hne.mono fun r hr =>
    periodLift_fermatCubic_emb hr (fun i => c * star (y i) ^ 2) z₀ z₁ z₂)
  have hW : HasFDerivAt (fun x => periodLift (n := 4) F₀ x
        ![sym((fun i => c * star (y i) ^ 2)), emb(z₀), emb(z₁), emb(z₂)])
      (fderiv ℝ (fun x => periodLift (n := 4) F₀ x
        ![sym((fun i => c * star (y i) ^ 2)), emb(z₀), emb(z₁), emb(z₂)]) emb(y))
      emb((fun i => y i + ((0 : ℝ) : ℂ) * a i)) := by
    rw [h0]
    exact ((differentiableAt_periodLift (n := 4) F₀ _
      (exists_pderiv_fermatCubic_ne hx)).continuousAlternatingMap_apply
      fun _ => differentiableAt_const _).hasFDerivAt
  have h := HasFDerivAt.comp_hasDerivAt (l := fun x => periodLift (n := 4) F₀ x
      ![sym((fun i => c * star (y i) ^ 2)), emb(z₀), emb(z₁), emb(z₂)])
    (f := fun r : ℝ => emb((fun i => y i + r * a i))) (0 : ℝ) hW hcurve
  refine (h.unique hval).trans ?_
  have hz (z : Fin 3 → ℂ) : complexDetForm 3 ![fun i => star (y i) * star (z i),
      fun i => star (y i) ^ 2, fun i => c * star (y i) ^ 2] = 0 := by
    rw [complexDetForm_three]
    ring
  simp only [Complex.ofReal_zero, zero_mul, add_zero, hz, sub_zero, mul_zero, zero_add]
  ring

end HodgeAtoms
