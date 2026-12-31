module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.dual_matrices
public import Mathlib.NumberTheory.Bernoulli
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.three_point
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

variable {H : Type*} [Ring H] [Algebra ℂ H] {I : Type*} (φ : Module.Basis I ℂ H)

/-- The coefficient `s_(l+j-1) B_j / j!`, times `λ^-(l+j-1)`, of the class `ch_l ψ^j`. -/
noncomputable def flowCoefficient {A : Type*} (tp : A → ℕ → ℂ) (j : ℕ) (z : ℕ × A) :
    Polynomial (Polynomial ℂ) :=
  lambdaConst (tp z.2 (z.1 + j - 1) * (bernoulli j : ℂ) / (j.factorial : ℂ)) (z.1 + j - 1)

theorem flowCoefficient_def {A : Type*} (tp : A → ℕ → ℂ) (j : ℕ) (z : ℕ × A) :
    flowCoefficient tp j z =
      lambdaConst (tp z.2 (z.1 + j - 1) * (bernoulli j : ℂ) / (j.factorial : ℂ)) (z.1 + j - 1) := by
  rfl

/-- The matrix of the class `∑_(l, α) s_(l+j-1) B_j / j! ch_l(V_α)`, polynomial in `λ⁻¹`. -/
noncomputable def flowMatrix (D : ℕ) {A : Type*} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (j : ℕ) (a b : I) : Polynomial ℂ :=
  ∑ z ∈ Finset.range (D + 1) ×ˢ (Finset.univ : Finset A), Polynomial.monomial (z.1 + j - 1)
    (tp z.2 (z.1 + j - 1) * (bernoulli j : ℂ) / (j.factorial : ℂ) * φ.repr (ch z.2 z.1 * φ b) a)

theorem flowMatrix_def (D : ℕ) {A : Type*} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (j : ℕ) (a b : I) : flowMatrix φ D ch tp j a b =
      ∑ z ∈ Finset.range (D + 1) ×ˢ (Finset.univ : Finset A), Polynomial.monomial (z.1 + j - 1)
        (tp z.2 (z.1 + j - 1) * (bernoulli j : ℂ) / (j.factorial : ℂ) *
          φ.repr (ch z.2 z.1 * φ b) a) := by rfl

/-- The matrix of the classes `exp (-u T) φ^e`. -/
noncomputable def dualOutput (φd : I → H) (D : ℕ) (T : Polynomial H) (b e : I) :
    Polynomial (Polynomial ℂ) :=
  ∑ y ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
    lambdaConst ((-1) ^ y.1 * (y.1.factorial : ℂ)⁻¹) y.2 * Polynomial.X ^ y.1 *
      algebraMap ℂ (Polynomial (Polynomial ℂ)) (φ.repr ((T ^ y.1).coeff y.2 * φd e) b)

theorem dualOutput_def (φd : I → H) (D : ℕ) (T : Polynomial H) (b e : I) :
    dualOutput φ φd D T b e = ∑ y ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
      lambdaConst ((-1) ^ y.1 * (y.1.factorial : ℂ)⁻¹) y.2 * Polynomial.X ^ y.1 *
        algebraMap ℂ (Polynomial (Polynomial ℂ)) (φ.repr ((T ^ y.1).coeff y.2 * φd e) b) := by rfl

theorem dualOutput_parity (φd : I → H) (D : ℕ) (T : Polynomial H) (deg : I → ℕ)
    (hγp : ∀ r p b e, φ.repr ((T ^ r).coeff p * φd e) b ≠ 0 → (Odd (deg b) ↔ Odd (deg e))) (b e : I)
    (h : dualOutput φ φd D T b e ≠ 0) : Odd (deg b) ↔ Odd (deg e) := by
  rw [dualOutput_def] at h
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hγp y.1 y.2 b e fun h' => hy (by rw [h', map_zero, mul_zero])

theorem flowMatrix_ne_zero (D : ℕ) {A : Type*} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (deg : I → ℕ)
    (hchp : ∀ α l a b, φ.repr (ch α l * φ b) a ≠ 0 → (Odd (deg a) ↔ Odd (deg b)))
    (j : ℕ) (a b : I) (h : flowMatrix φ D ch tp j a b ≠ 0) : Odd (deg a) ↔ Odd (deg b) := by
  rw [flowMatrix_def] at h
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hchp z.2 z.1 a b fun h' => hz (by rw [h', mul_zero, Polynomial.monomial_zero_right])

/-- The odd Bernoulli numbers after the first vanish. -/
theorem flowMatrix_odd (D : ℕ) {A : Type*} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (j : ℕ) (a b : I) (hj : Odd j) (hj1 : j ≠ 1) : flowMatrix φ D ch tp j a b = 0 := by
  rw [flowMatrix_def]
  refine Finset.sum_eq_zero fun z _ => ?_
  have h : bernoulli j = 0 :=
    bernoulli_eq_zero_of_odd hj (lt_of_le_of_ne hj.pos (Ne.symm hj1))
  rw [h]
  simp

theorem C_flowMatrix (D : ℕ) {A : Type*} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (j : ℕ) (a b : I) : Polynomial.C (flowMatrix φ D ch tp j a b) =
      ∑ z ∈ Finset.range (D + 1) ×ˢ (Finset.univ : Finset A), flowCoefficient tp j z *
        algebraMap ℂ (Polynomial (Polynomial ℂ)) (φ.repr (ch z.2 z.1 * φ b) a) := by
  rw [flowMatrix_def, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [flowCoefficient_def, algebraMap_eq_lambdaConst, lambdaConst_mul, add_zero, ← lambdaConst_def]

variable [Fintype I]

theorem flowMatrix_unit (D : ℕ) {A : Type*} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (j : ℕ) (a : I) : ∑ b, Polynomial.C (flowMatrix φ D ch tp j a b) *
      Polynomial.C (Polynomial.C (φ.repr 1 b)) =
      ∑ z ∈ Finset.range (D + 1) ×ˢ (Finset.univ : Finset A), flowCoefficient tp j z *
        algebraMap ℂ (Polynomial (Polynomial ℂ)) (φ.repr (ch z.2 z.1) a) := by
  simp only [C_flowMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := repr_mul_expand φ (ch z.2 z.1) 1 a
  rw [mul_one] at h
  rw [h, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul (algebraMap ℂ (Polynomial (Polynomial ℂ)))]
  simp [algebraMap_eq_lambdaConst, lambdaConst_def, Polynomial.monomial_zero_left]
  rw [mul_assoc]

/-- The derivative in `u` of the matrix of the dual output classes. -/
theorem derivative_dualOutput (φd : I → H) (D : ℕ) (T : Polynomial H) (hT : T ^ (D + 1) = 0)
    (hTD : ∀ r i, D < i → (T ^ r).coeff i = 0) {A : Type*} [Fintype A] (ch : A → ℕ → H)
    (tp : A → ℕ → ℂ) (hTch : ∀ l, l ≤ D → T.coeff l = ∑ α, tp α l • ch α l) (b e : I) :
    Polynomial.derivative (dualOutput φ φd D T b e) =
      2 * ∑ b', Polynomial.C (flowMatrix φ D ch tp 1 b b') * dualOutput φ φd D T b' e := by
  rw [derivative_exp_matrix φ φd D T hT hTD (dualOutput φ φd D T) (fun b e => by
    rw [dualOutput_def, Finset.sum_product]) b e, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  have hneg : ∀ a b : Polynomial (Polynomial ℂ), -(a * b) = (-a) * b :=
    fun a b => (neg_mul a b).symm
  rw [hneg, ← mul_assoc]
  congr 1
  rw [flowMatrix_def, Finset.sum_product, map_sum, Finset.mul_sum]
  have hstep : -(∑ l ∈ Finset.range (D + 1), lambdaConst ((φ.repr (T.coeff l * φ b')) b) l) =
      ∑ l ∈ Finset.range (D + 1), -lambdaConst ((φ.repr (T.coeff l * φ b')) b) l :=
    (Finset.sum_neg_distrib (fun l : ℕ => lambdaConst ((φ.repr (T.coeff l * φ b')) b) l)).symm
  rw [hstep]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hTch l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), Finset.sum_mul, map_sum,
    Finsupp.finsetSum_apply, lambdaConst_sum, map_sum, Finset.mul_sum]
  have hstep2 : -(∑ x : A, lambdaConst ((φ.repr (tp x l • ch x l * φ b')) b) l) =
      ∑ x : A, -lambdaConst ((φ.repr (tp x l • ch x l * φ b')) b) l :=
    (Finset.sum_neg_distrib (fun x : A => lambdaConst ((φ.repr (tp x l • ch x l * φ b')) b) l)).symm
  rw [hstep2]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h2 : (2 : Polynomial (Polynomial ℂ)) = lambdaConst 2 0 := by
    rw [← algebraMap_eq_lambdaConst, map_ofNat]
  have hn : ∀ x k, -lambdaConst x k = lambdaConst (-x) k := fun x k => by
    rw [lambdaConst_def, lambdaConst_def, map_neg, map_neg]
  rw [← lambdaConst_def, h2, lambdaConst_mul, hn, zero_add, Nat.add_sub_cancel]
  congr 1
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul, bernoulli_one]
  push_cast
  simp
  ring

end HodgeAtoms.QRR
