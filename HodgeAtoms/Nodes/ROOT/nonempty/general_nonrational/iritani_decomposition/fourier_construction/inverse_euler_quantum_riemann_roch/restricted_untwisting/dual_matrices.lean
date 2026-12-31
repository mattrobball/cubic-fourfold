module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

section Duality

variable {H : Type*} [Ring H] [Algebra ℂ H] {I : Type*} [Fintype I] [DecidableEq I]
  (φ : Module.Basis I ℂ H) (φd : I → H) (J : H →ₗ[ℂ] ℂ)
  (hδ : ∀ i j, J (φ j * φd i) = if j = i then 1 else 0)

include hδ in
/-- A class is determined by its pairings with a basis, and expands in the dual family. -/
theorem dual_expansion (x : H) : ∑ i, J (φ i * x) • φd i = x := by
  have : Module.Finite ℂ H := Module.Finite.of_basis φ
  let U : H →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i => J.comp (LinearMap.mulLeft ℂ (φ i))
  have hU : ∀ y i, U y i = J (φ i * y) := fun y i => rfl
  have hsum : ∀ f : I → ℂ, U (∑ i, f i • φd i) = f := by
    intro f
    funext j
    rw [hU, Finset.mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  have hsurj : Function.Surjective U := fun f => ⟨_, hsum f⟩
  have hinj : Function.Injective U :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_eq_card_basis φ, Module.finrank_fintype_fun_eq_card])).mpr hsurj
  apply hinj
  rw [hsum fun i => J (φ i * x)]
  rfl

include hδ in
/-- The transpose of the multiplication by a central class is the multiplication on the dual
family. -/
theorem central_mul_dual (c : H) (hc : ∀ x, c * x = x * c) (μ : I) :
    ∑ e, φ.repr (c * φ e) μ • φd e = c * φd μ := by
  rw [← dual_expansion φ φd J hδ (c * φd μ)]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  have h : φ e * (c * φd μ) = c * φ e * φd μ := by rw [← mul_assoc, hc]
  rw [h]
  conv_rhs => rw [← φ.sum_repr (c * φ e)]
  rw [Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

omit [DecidableEq I] in
/-- The matrix of a product with a class. -/
theorem repr_mul_expand (c y : H) (b : I) :
    φ.repr (c * y) b = ∑ b', φ.repr (c * φ b') b * φ.repr y b' := by
  conv_lhs => rw [← φ.sum_repr y]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

variable {R : Type*} [CommRing R] [Algebra ℂ R] {ι κ : Type*}

include hδ in
/-- The matrix of the operator and the matrix of the dual output classes commute up to the parity
sign. -/
theorem output_matrix_dual (deg : I → ℕ) (zs : Finset ι) (ch : ι → H)
    (hch : ∀ z x, ch z * x = x * ch z)
    (hchp : ∀ z a b, φ.repr (ch z * φ b) a ≠ 0 → (Odd (deg a) ↔ Odd (deg b)))
    (coef : ι → R) (ys : Finset κ) (cy : κ → R) (v : κ → H)
    (P γ : I → I → R)
    (hP : ∀ a b, P a b = ∑ z ∈ zs, coef z * algebraMap ℂ R (φ.repr (ch z * φ b) a))
    (hγ : ∀ b e, γ b e = ∑ y ∈ ys, cy y * algebraMap ℂ R (φ.repr (v y * φd e) b)) (b μ : I) :
    ∑ e, (-1) ^ deg e * (γ b e * P μ e) = (-1) ^ deg μ * ∑ b', P b b' * γ b' μ := by
  have hsign : ∀ e, (-1 : R) ^ deg e * P μ e = (-1) ^ deg μ * P μ e := by
    intro e
    rw [hP, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : φ.repr (ch z * φ e) μ = 0
    · rw [h, map_zero, mul_zero, mul_zero, mul_zero]
    · have h1 := hchp z μ e h
      congr 1
      rcases Nat.even_or_odd (deg e) with he | ho
      · rw [he.neg_one_pow, (Nat.not_odd_iff_even.mp fun h2 =>
          Nat.not_odd_iff_even.mpr he (h1.mp h2)).neg_one_pow]
      · rw [ho.neg_one_pow, (h1.mpr ho).neg_one_pow]
  have h1 : ∀ e, (-1) ^ deg e * (γ b e * P μ e) = (-1) ^ deg μ * (γ b e * P μ e) := fun e => by
    rw [mul_left_comm, hsign, mul_left_comm]
  rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.mul_sum]
  congr 1
  have h2 : ∀ z y, ∑ e, φ.repr (v y * φd e) b * φ.repr (ch z * φ e) μ =
      ∑ b', φ.repr (ch z * φ b') b * φ.repr (v y * φd μ) b' := by
    intro z y
    rw [← repr_mul_expand, ← mul_assoc, hch z (v y), mul_assoc,
      ← central_mul_dual φ φd J hδ (ch z) (hch z) μ, Finset.mul_sum, map_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have h3 : ∑ e, γ b e * P μ e = ∑ z ∈ zs, ∑ y ∈ ys, coef z * cy y *
      algebraMap ℂ R (∑ e, φ.repr (v y * φd e) b * φ.repr (ch z * φ e) μ) := by
    simp only [hP, hγ, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e _ => by ring
  have h4 : ∑ b', P b b' * γ b' μ = ∑ z ∈ zs, ∑ y ∈ ys, coef z * cy y *
      algebraMap ℂ R (∑ b', φ.repr (ch z * φ b') b * φ.repr (v y * φd μ) b') := by
    simp only [hP, hγ, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans ?_))
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h3, h4]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by rw [h2]

end Duality

section Exponential

variable {H : Type*} [Ring H] [Algebra ℂ H]

/-- The constant `c λ⁻ᵏ` in the polynomials in `λ⁻¹` and `u`. -/
noncomputable def lambdaConst (c : ℂ) (k : ℕ) : Polynomial (Polynomial ℂ) :=
  Polynomial.C (Polynomial.monomial k c)

theorem lambdaConst_def (c : ℂ) (k : ℕ) :
    lambdaConst c k = Polynomial.C (Polynomial.monomial k c) := by rfl

theorem lambdaConst_mul (c c' : ℂ) (k k' : ℕ) :
    lambdaConst c k * lambdaConst c' k' = lambdaConst (c * c') (k + k') := by
  rw [lambdaConst_def, lambdaConst_def, lambdaConst_def, ← Polynomial.C_mul,
    Polynomial.monomial_mul_monomial]

theorem algebraMap_eq_lambdaConst (c : ℂ) :
    algebraMap ℂ (Polynomial (Polynomial ℂ)) c = lambdaConst c 0 := by
  rw [lambdaConst_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
  rfl

/-- The product rule for the coefficientwise extension of a linear form to polynomials whose
coefficients vanish above `D`. -/
theorem sum_coeff_mul (D : ℕ) (X Y : Polynomial H) (hX : ∀ i, D < i → X.coeff i = 0)
    (hY : ∀ i, D < i → Y.coeff i = 0) (hXY : ∀ i, D < i → (X * Y).coeff i = 0)
    (f : H →ₗ[ℂ] ℂ) (c : ℂ) :
    ∑ p ∈ Finset.range (D + 1), lambdaConst (c * f ((X * Y).coeff p)) p =
      ∑ l ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (D + 1),
        lambdaConst (c * f (X.coeff l * Y.coeff p)) (l + p) := by
  have h0 : ∀ k, lambdaConst 0 k = 0 := fun k => by simp [lambdaConst_def]
  have hadd : ∀ {α : Type} (s : Finset α) (g : α → ℂ) (k : ℕ),
      lambdaConst (∑ x ∈ s, g x) k = ∑ x ∈ s, lambdaConst (g x) k := by
    intro α s g k
    simp only [lambdaConst_def, map_sum]
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * D + 1))
    (g := fun x : ℕ × ℕ => x.1 + x.2) fun x hx => by
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
      omega]
  have h1 : ∑ p ∈ Finset.range (D + 1), lambdaConst (c * f ((X * Y).coeff p)) p =
      ∑ p ∈ Finset.range (2 * D + 1), lambdaConst (c * f ((X * Y).coeff p)) p :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun p _ hp => by
      rw [hXY p (by simpa using hp), map_zero, mul_zero, h0]
  rw [h1]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_mul, map_sum, Finset.mul_sum, hadd]
  symm
  have h2 : ∀ x ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
      (fun x : ℕ × ℕ => x.1 + x.2 = n), lambdaConst (c * f (X.coeff x.1 * Y.coeff x.2))
        (x.1 + x.2) = lambdaConst (c * f (X.coeff x.1 * Y.coeff x.2)) n := fun x hx => by
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h2]
  refine Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_
  · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
  · have h3 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hx'
    by_cases hl : D < x.1
    · rw [hX _ hl, zero_mul, map_zero, mul_zero, h0]
    · by_cases hr : D < x.2
      · rw [hY _ hr, mul_zero, map_zero, mul_zero, h0]
      · exact absurd h3 (hx' ⟨by omega, by omega⟩)

/-- The derivative in `u` of the matrix of the classes `exp (-u X) φ^e`, for a nilpotent polynomial
`X` in `λ⁻¹`, is minus the product with the matrix of `X`. -/
theorem derivative_exp_matrix {I : Type*} [Fintype I] (φ : Module.Basis I ℂ H) (φd : I → H)
    (D : ℕ) (X : Polynomial H) (hX : X ^ (D + 1) = 0)
    (hXD : ∀ r i, D < i → (X ^ r).coeff i = 0) (γ : I → I → Polynomial (Polynomial ℂ))
    (hγ : ∀ b e, γ b e = ∑ r ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (D + 1),
      lambdaConst ((-1) ^ r * (r.factorial : ℂ)⁻¹) p * Polynomial.X ^ r *
        algebraMap ℂ (Polynomial (Polynomial ℂ)) (φ.repr ((X ^ r).coeff p * φd e) b)) (b e : I) :
    Polynomial.derivative (γ b e) = -∑ b', (∑ l ∈ Finset.range (D + 1),
      lambdaConst (φ.repr (X.coeff l * φ b') b) l) * γ b' e := by
  let f : I → H →ₗ[ℂ] ℂ := fun b => (Finsupp.lapply b).comp
    (φ.repr.toLinearMap.comp (LinearMap.mulRight ℂ (φd e)))
  have hf : ∀ b h, f b h = φ.repr (h * φd e) b := fun b h => rfl
  let a : ℕ → ℂ := fun r => (-1) ^ r * (r.factorial : ℂ)⁻¹
  have hγ' : ∀ b, γ b e = ∑ r ∈ Finset.range (D + 1), Polynomial.X ^ r *
      ∑ p ∈ Finset.range (D + 1), lambdaConst (a r * f b ((X ^ r).coeff p)) p := by
    intro b
    rw [hγ]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := lambdaConst_mul (a r) (f b ((X ^ r).coeff p)) p 0
    rw [add_zero] at h
    rw [← h, algebraMap_eq_lambdaConst, hf]
    ring
  have hda : ∀ r : ℕ, ((r + 1 : ℕ) : ℂ) * a (r + 1) = -a r := by
    intro r
    have h1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have h2 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simp only [a, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring
  have hconst : ∀ c k, Polynomial.derivative (lambdaConst c k) = 0 := fun c k => by
    rw [lambdaConst_def, Polynomial.derivative_C]
  have hnat : ∀ (n : ℕ) (c : ℂ) (k : ℕ), (n : Polynomial (Polynomial ℂ)) * lambdaConst c k =
      lambdaConst ((n : ℂ) * c) k := fun n c k => by
    rw [← map_natCast (algebraMap ℂ (Polynomial (Polynomial ℂ))) n, algebraMap_eq_lambdaConst,
      lambdaConst_mul, zero_add]
  have hd : Polynomial.derivative (γ b e) = ∑ r ∈ Finset.range (D + 1), Polynomial.X ^ r *
      ∑ p ∈ Finset.range (D + 1), lambdaConst (-a r * f b ((X * X ^ r).coeff p)) p := by
    have hsum : ∀ g : ℕ → ℂ, Polynomial.derivative
        (∑ p ∈ Finset.range (D + 1), lambdaConst (g p) p) = 0 := fun g => by
      rw [Polynomial.derivative_sum]
      exact Finset.sum_eq_zero fun p _ => hconst _ _
    have hlast : ∑ p ∈ Finset.range (D + 1), lambdaConst (-a D * f b ((X * X ^ D).coeff p)) p
        = 0 := by
      rw [← pow_succ', hX]
      simp [lambdaConst_def]
    have hfirst : Polynomial.derivative ((Polynomial.X : Polynomial (Polynomial ℂ)) ^ 0 *
        ∑ p ∈ Finset.range (D + 1), lambdaConst (a 0 * f b ((X ^ 0).coeff p)) p) = 0 := by
      rw [pow_zero, one_mul, hsum]
    rw [hγ', Polynomial.derivative_sum, Finset.sum_range_succ', hfirst, add_zero,
      Finset.sum_range_succ (fun r => Polynomial.X ^ r *
        ∑ p ∈ Finset.range (D + 1), lambdaConst (-a r * f b ((X * X ^ r).coeff p)) p) D,
      hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.derivative_mul, hsum, mul_zero, add_zero,
      Polynomial.derivative_X_pow, Nat.add_sub_cancel, map_natCast,
      mul_comm (((r + 1 : ℕ) : Polynomial (Polynomial ℂ))), mul_assoc]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hnat, ← mul_assoc, hda, pow_succ']
  have hexp : ∀ r, ∑ p ∈ Finset.range (D + 1), lambdaConst (-a r * f b ((X * X ^ r).coeff p)) p =
      -∑ b', (∑ l ∈ Finset.range (D + 1), lambdaConst (φ.repr (X.coeff l * φ b') b) l) *
        ∑ p ∈ Finset.range (D + 1), lambdaConst (a r * f b' ((X ^ r).coeff p)) p := by
    intro r
    have hX1 : ∀ i, D < i → X.coeff i = 0 := fun i hi => by simpa using hXD 1 i hi
    rw [sum_coeff_mul D X (X ^ r) hX1 (hXD r) (fun i hi => by rw [← pow_succ']; exact hXD _ i hi)]
    have hR : ∀ g : I → ℕ → ℕ → Polynomial (Polynomial ℂ),
        ∑ b', ∑ l ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (D + 1), g b' l p =
          ∑ l ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (D + 1), ∑ b', g b' l p := fun g =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm)
    simp only [Finset.sum_mul_sum]
    rw [hR, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [lambdaConst_mul, hf]
    rw [mul_assoc (X.coeff l), repr_mul_expand]
    simp only [lambdaConst_def, ← map_sum, ← map_neg]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b' _ => by ring
  have key : ∀ (A : I → Polynomial (Polynomial ℂ)) (Y : ℕ → I → Polynomial (Polynomial ℂ)),
      ∑ r ∈ Finset.range (D + 1), Polynomial.X ^ r * ∑ b', A b' * Y r b' =
        ∑ b', A b' * ∑ r ∈ Finset.range (D + 1), Polynomial.X ^ r * Y r b' := by
    intro A Y
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun r _ => by ring
  have h3 : Polynomial.derivative (γ b e) = -∑ r ∈ Finset.range (D + 1), Polynomial.X ^ r *
      ∑ b', (∑ l ∈ Finset.range (D + 1), lambdaConst (φ.repr (X.coeff l * φ b') b) l) *
        ∑ p ∈ Finset.range (D + 1), lambdaConst (a r * f b' ((X ^ r).coeff p)) p := by
    rw [hd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [hexp r]; ring
  rw [h3, key (fun b' => ∑ l ∈ Finset.range (D + 1), lambdaConst (φ.repr (X.coeff l * φ b') b) l)
    fun r b' => ∑ p ∈ Finset.range (D + 1), lambdaConst (a r * f b' ((X ^ r).coeff p)) p]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun b' _ => by rw [hγ'])

end Exponential

end HodgeAtoms.QRR
