module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.numeric_matrix
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrExponent
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

public section

open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

/-- Reindexing a sum over `l + j = κ + 1 ≤ n + 1` by `j` and `l`. -/
theorem sum_antidiagonal_box {M : Type*} [AddCommMonoid M] (n D : ℕ) (g : ℕ → ℕ → M)
    (h0 : g 0 0 = 0) (hn : ∀ l j, n + 1 < l + j → g l j = 0) (hD : ∀ l j, D < l → g l j = 0) :
    ∑ κ ∈ Finset.range (n + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (κ + 1), g x.1 x.2 =
      ∑ j ∈ Finset.range (n + 1 + 1), ∑ l ∈ Finset.range (D + 1), g l j := by
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.2) ?_ ?_ ?_ ?_
  · rintro ⟨κ, l, j⟩ hp h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : l ≤ D := not_lt.mp fun h' => h (hD l j h')
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨κ, l, j⟩ hp _ ⟨κ', l', j'⟩ hp' _ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain rfl : κ = κ' := by omega
    rfl
  · rintro ⟨l, j⟩ hp h
    have h1 : l + j ≤ n + 1 := not_lt.mp fun h' => h (hn l j h')
    have h2 : l + j ≠ 0 := fun h' => h (by
      obtain ⟨rfl, rfl⟩ : l = 0 ∧ j = 0 := by omega
      exact h0)
    refine ⟨⟨l + j - 1, l, j⟩, ?_, h, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  · intro _ _ _
    rfl

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {H : Type} [Ring H] [Algebra ℂ H] {I : Type} (φ : Module.Basis I ℂ H)

theorem stageLambda_one_pow (n k : ℕ) :
    stageLambda (Γ := Γ) ω degx pos n 1 ^ k = stageLambda ω degx pos n k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, ih, stageLambda_mul]

theorem aeval_monomial_stageLambda (n k : ℕ) (c : ℂ) :
    Polynomial.aeval (stageLambda (Γ := Γ) ω degx pos n 1) (Polynomial.monomial k c) =
      c • stageLambda ω degx pos n k := by
  rw [Polynomial.aeval_monomial, stageLambda_one_pow, ← Algebra.smul_def]

theorem aeval_flowMatrix (n D : ℕ) {A : Type} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (j : ℕ) (a b : I) :
    Polynomial.aeval (stageLambda (Γ := Γ) ω degx pos n 1) (flowMatrix φ D ch tp j a b) =
      ∑ z ∈ Finset.range (D + 1) ×ˢ (Finset.univ : Finset A),
        (tp z.2 (z.1 + j - 1) * (bernoulli j : ℂ) / (j.factorial : ℂ) *
          φ.repr (ch z.2 z.1 * φ b) a) • stageLambda ω degx pos n (z.1 + j - 1) := by
  rw [flowMatrix_def, map_sum]
  exact Finset.sum_congr rfl fun z _ => aeval_monomial_stageLambda ω degx pos n _ _

theorem aeval_flowMatrix_eq_zero (n D : ℕ) {A : Type} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (j : ℕ) (a b : I) (hj : n + 1 < j) :
    Polynomial.aeval (stageLambda (Γ := Γ) ω degx pos n 1) (flowMatrix φ D ch tp j a b) = 0 := by
  rw [aeval_flowMatrix]
  exact Finset.sum_eq_zero fun z _ => by
    rw [stageLambda_eq_zero ω degx pos n _ (by omega), smul_zero]

/-- The exponent of the operator acts on the coordinates by the matrices of the flow. -/
theorem loopCoord_qrrExponent [Fintype I] (n D : ℕ) {A : Type} [Fintype A] (weight : A → ℤ)
    (ch : A → ℕ → H) (hD : ∀ α l, D < l → ch α l = 0) (k : ℤ) (a : I)
    (x : LoopStage ω degx pos H n) :
    loopCoord ω degx pos φ n k a (Algebra.lmul ℂ (LoopStage ω degx pos H n)
      (qrrExponent ω degx pos H weight ch n) x) =
      ∑ j ∈ Finset.range (n + 1 + 1), ∑ b, (((-1 : ℤ) ^ (j + 1)) • Polynomial.aeval
        (stageLambda ω degx pos n 1) (flowMatrix φ D ch (fun α => twistParameter (weight α)) j a b)) *
          loopCoord ω degx pos φ n (k + 1 - (j : ℤ)) b x := by
  let g : A → ℕ → ℕ → Stage ω degx pos n := fun α l j =>
    ∑ b, (((-1 : ℂ) ^ (j + 1) * (twistParameter (weight α) (l + j - 1) * (bernoulli j : ℂ) /
      (j.factorial : ℂ) * φ.repr (ch α l * φ b) a)) • stageLambda ω degx pos n (l + j - 1)) *
        loopCoord ω degx pos φ n (k + 1 - (j : ℤ)) b x
  have h1 : loopCoord ω degx pos φ n k a (Algebra.lmul ℂ (LoopStage ω degx pos H n)
      (qrrExponent ω degx pos H weight ch n) x) = ∑ α, ∑ κ ∈ Finset.range (n + 1),
        ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (κ + 1), g α y.1 y.2 := by
    rw [qrrExponent, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [lmul_qrrTerm, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hκ : y.1 + y.2 - 1 = κ := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
      omega
    rw [LinearMap.smul_apply, map_smul, loopCoord_loopStageMul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hκ, show k - ((y.2 : ℤ) - 1) = k + 1 - (y.2 : ℤ) by ring, ← smul_mul_assoc, smul_smul]
    congr 2
    rw [qrrCoefficient]
    ring
  have h2 : ∀ α, ∑ κ ∈ Finset.range (n + 1), ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (κ + 1),
      g α y.1 y.2 = ∑ j ∈ Finset.range (n + 1 + 1), ∑ l ∈ Finset.range (D + 1), g α l j := by
    intro α
    refine sum_antidiagonal_box n D (g α) ?_ (fun l j h => ?_) fun l j h => ?_
    · refine Finset.sum_eq_zero fun b _ => ?_
      simp [twistParameter]
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [stageLambda_eq_zero ω degx pos n _ (by omega), smul_zero, zero_mul]
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [hD α l h, zero_mul, map_zero, Finsupp.zero_apply, mul_zero, mul_zero, zero_smul, zero_mul]
  rw [h1, Finset.sum_congr rfl fun α _ => h2 α, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [aeval_flowMatrix, Finset.sum_product, Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [g]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  push_cast
  rfl

end HodgeAtoms.QRR
