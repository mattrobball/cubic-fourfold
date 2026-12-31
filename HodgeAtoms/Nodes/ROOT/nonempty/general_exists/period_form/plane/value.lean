module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.determinants
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.fermat
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.normal_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.tangent_value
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

/-- The exterior derivative of the period lift of the Fermat cubic, on a multiple of the dual vector
and four vectors `e`, `i e`, `f`, `i f` of the space of the vectors `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
@[blueprint "nl_fermat_period_value"]
theorem extDeriv_periodLift_fermatCubic {y : Fin 3 → ℂ} (hy : y ≠ 0) (g : ℂ) (e f : Fin 3 → ℂ) :
    extDeriv (periodLift (n := 4) F₀) emb(y) (vecCons (-(g • dualVector F₀ emb(y)))
        ![emb(e), emb((Complex.I • e)), emb(f), emb((Complex.I • f))]) =
      -(32 / 27) * (g * star (y 0 * y 1 * y 2)) *
        ((‖complexDetForm 3 ![y, e, f]‖ ^ 2 / (∑ i, ‖y i‖ ^ 4) ^ 3 : ℝ) : ℂ) := by
  have hx := planeVector_ne_zero hy
  set τ : ℂ := ((3 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ with hτ
  have h6 : ((6 * ∑ i, ‖y i‖ ^ 4 : ℝ) : ℂ)⁻¹ = τ / 2 := by
    rw [hτ]
    push_cast
    rw [mul_inv, mul_inv]
    ring
  set c : ℂ := -(g * τ / 2) with hc
  have hu : -(g • dualVector F₀ emb(y)) = sym((fun i => c * star (y i) ^ 2)) := by
    rw [dualVector_fermatCubic_emb, h6]
    funext i
    fin_cases i <;> simp [hc] <;> ring
  -- the first term is zero
  have hfirst := fderiv_periodLift_fermatCubic_normal hy (-g) ![e, Complex.I • e, f, Complex.I • f]
  have hfam : (fun j : Fin 4 => emb((![e, Complex.I • e, f, Complex.I • f] j))) =
      ![emb(e), emb((Complex.I • e)), emb(f), emb((Complex.I • f))] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hfam, neg_smul, hu] at hfirst
  rw [hu]
  set u : Fin 6 → ℂ := sym((fun i => c * star (y i) ^ 2)) with hudef
  set v₀ : Fin 6 → ℂ := emb(e) with hv₀
  set v₁ : Fin 6 → ℂ := emb((Complex.I • e)) with hv₁
  set v₂ : Fin 6 → ℂ := emb(f) with hv₂
  set v₃ : Fin 6 → ℂ := emb((Complex.I • f)) with hv₃
  have r0 : (0 : Fin 5).removeNth (vecCons u ![v₀, v₁, v₂, v₃]) = ![v₀, v₁, v₂, v₃] := by
    ext i : 1; fin_cases i <;> rfl
  have r1 : (1 : Fin 5).removeNth (vecCons u ![v₀, v₁, v₂, v₃]) = ![u, v₁, v₂, v₃] := by
    ext i : 1; fin_cases i <;> rfl
  have r2 : (2 : Fin 5).removeNth (vecCons u ![v₀, v₁, v₂, v₃]) = ![u, v₀, v₂, v₃] := by
    ext i : 1; fin_cases i <;> rfl
  have r3 : (3 : Fin 5).removeNth (vecCons u ![v₀, v₁, v₂, v₃]) = ![u, v₀, v₁, v₃] := by
    ext i : 1; fin_cases i <;> rfl
  have r4 : (4 : Fin 5).removeNth (vecCons u ![v₀, v₁, v₂, v₃]) = ![u, v₀, v₁, v₂] := by
    ext i : 1; fin_cases i <;> rfl
  refine (extDeriv_apply (differentiableAt_periodLift (n := 4) F₀ _
    (exists_pderiv_fermatCubic_ne hx)) _).trans ?_
  refine (Fin.sum_univ_five _).trans ?_
  rw [r0, r1, r2, r3, r4]
  have t1 := fderiv_periodLift_fermatCubic_tangent hy c e (Complex.I • e) f (Complex.I • f)
  have t2 := fderiv_periodLift_fermatCubic_tangent hy c (Complex.I • e) e f (Complex.I • f)
  have t3 := fderiv_periodLift_fermatCubic_tangent hy c f e (Complex.I • e) (Complex.I • f)
  have t4 := fderiv_periodLift_fermatCubic_tangent hy c (Complex.I • f) e (Complex.I • e) f
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (fun t : ℂ => (-1 : ℤ) ^ (0 : ℕ) • t) hfirst)
    (congrArg (fun t : ℂ => (-1 : ℤ) ^ (1 : ℕ) • t) t1))
    (congrArg (fun t : ℂ => (-1 : ℤ) ^ (2 : ℕ) • t) t2))
    (congrArg (fun t : ℂ => (-1 : ℤ) ^ (3 : ℕ) • t) t3))
    (congrArg (fun t : ℂ => (-1 : ℤ) ^ (4 : ℕ) • t) t4)).trans ?_
  -- the determinants with factors `i`
  set d : ℂ := complexDetForm 3 ![y, e, f] with hd
  have a1 : complexDetForm 3 ![Complex.I • e, e, y] = 0 := by
    simp only [complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a2 : complexDetForm 3 ![f, e, y] = -d := by
    simp only [hd, complexDetForm_three]; ring
  have a3 : complexDetForm 3 ![Complex.I • f, e, y] = -(Complex.I * d) := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a4 : complexDetForm 3 ![e, Complex.I • e, y] = 0 := by
    simp only [complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a5 : complexDetForm 3 ![f, Complex.I • e, y] = -(Complex.I * d) := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a6 : complexDetForm 3 ![Complex.I • f, Complex.I • e, y] = -(Complex.I * Complex.I * d) := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a7 : complexDetForm 3 ![e, f, y] = d := by
    simp only [hd, complexDetForm_three]; ring
  have a8 : complexDetForm 3 ![Complex.I • e, f, y] = Complex.I * d := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a9 : complexDetForm 3 ![Complex.I • f, f, y] = 0 := by
    simp only [complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a10 : complexDetForm 3 ![e, Complex.I • f, y] = Complex.I * d := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a11 : complexDetForm 3 ![Complex.I • e, Complex.I • f, y] = Complex.I * Complex.I * d := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have a12 : complexDetForm 3 ![f, Complex.I • f, y] = 0 := by
    simp only [complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have b1 : complexDetForm 3 ![y, Complex.I • e, Complex.I • f] = Complex.I * Complex.I * d := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have b2 : complexDetForm 3 ![y, Complex.I • e, f] = Complex.I * d := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  have b3 : complexDetForm 3 ![y, e, Complex.I • f] = Complex.I * d := by
    simp only [hd, complexDetForm_three, Pi.smul_apply, smul_eq_mul]; ring
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, b1, b2, b3, ← hτ]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hdd : ((‖d‖ ^ 2 / (∑ i, ‖y i‖ ^ 4) ^ 3 : ℝ) : ℂ) = 27 * τ ^ 3 * (star d * d) := by
    have h : star d * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Complex.conj_mul' d
    rw [h, hτ]
    push_cast
    rw [mul_inv, mul_pow]
    ring
  rw [hdd, hc]
  simp only [star_neg, star_mul', star_zero, hI, zero_mul]
  generalize star d = d', star (y 0) = y₀, star (y 1) = y₁, star (y 2) = y₂
  norm_num
  linear_combination (16 * τ ^ 3 * g * y₀ * y₁ * y₂ * d' * d) * Complex.I_sq

end HodgeAtoms
