module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.NumberTheory.BernoulliPolynomials
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.Algebra.Polynomial.Laurent.Basic

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)

/-- The rational scalar `1/k!` in `H[z,z⁻¹]`. -/
def ratInvFact (k : ℕ) : R0 :=
  algebraMap ℚ R0 ((k.factorial : ℚ)⁻¹)

@[simp] theorem ratInvFact_zero : ratInvFact (H := H) 0 = 1 := by
  simp [ratInvFact]

/-- The falling product `∏_{i<K} (e - (r - 1 - i) z)`. -/
def fallingCoeff (e : R0) (r : ℤ) (K : ℕ) : R0 :=
  ∏ i ∈ Finset.range K,
    (e - (((r - 1 - (i : ℤ) : ℤ)) : R0) * LaurentPolynomial.T 1)

@[simp] theorem fallingCoeff_zero (e : R0) (r : ℤ) : fallingCoeff e r 0 = 1 := by
  simp [fallingCoeff]

@[simp] theorem fallingCoeff_succ (e : R0) (r : ℤ) (K : ℕ) :
    fallingCoeff e r (K + 1) =
      fallingCoeff e r K *
        (e - (((r - 1 - (K : ℤ) : ℤ)) : R0) * LaurentPolynomial.T 1) := by
  simp [fallingCoeff, Finset.prod_range_succ]

theorem fallingCoeff_succ_left (e : R0) (r : ℤ) (K : ℕ) :
    fallingCoeff e r (K + 1) =
      (e - (((r - 1 : ℤ)) : R0) * LaurentPolynomial.T 1) *
        fallingCoeff e (r - 1) K := by
  induction K with
  | zero => simp [fallingCoeff]
  | succ K ih =>
      rw [fallingCoeff_succ e r (K + 1), ih, fallingCoeff_succ e (r - 1) K]
      have hfac : (((r - 1 - ((K + 1 : ℕ) : ℤ) : ℤ)) : R0) =
          ((((r - 1) - 1 - (K : ℤ) : ℤ)) : R0) := by
        congr 1; push_cast; ring
      rw [hfac]
      ring

theorem fallingCoeff_shift (e : R0) (r : ℤ) (K : ℕ) :
    fallingCoeff e r (K + 1) =
      fallingCoeff e (r + 1) (K + 1) +
        (((K + 1 : ℕ) : R0) * LaurentPolynomial.T 1) * fallingCoeff e r K := by
  induction K with
  | zero =>
      simp [fallingCoeff_succ]
      ring
  | succ K ih =>
      have hAg : (e - (((r + 1 - 1 - ((K + 1 : ℕ) : ℤ) : ℤ)) : R0) *
            LaurentPolynomial.T 1) =
          e - (((r - 1 - (K : ℤ) : ℤ)) : R0) * LaurentPolynomial.T 1 := by
        have h : r + 1 - 1 - ((K + 1 : ℕ) : ℤ) = r - 1 - (K : ℤ) := by
          push_cast; ring
        rw [h]
      have hAf : (e - (((r - 1 - ((K + 1 : ℕ) : ℤ) : ℤ)) : R0) *
            LaurentPolynomial.T 1) =
          (e - (((r - 1 - (K : ℤ) : ℤ)) : R0) * LaurentPolynomial.T 1) +
            LaurentPolynomial.T 1 := by
        have h : r - 1 - ((K + 1 : ℕ) : ℤ) = (r - 1 - (K : ℤ)) - 1 := by
          push_cast; ring
        rw [h]
        push_cast
        ring
      let H := fallingCoeff e r K
      let G := fallingCoeff e (r + 1) (K + 1)
      let Ag := e - (((r - 1 - (K : ℤ) : ℤ)) : R0) * LaurentPolynomial.T 1
      have hH : H * Ag = G + ((K + 1 : ℕ) : R0) * LaurentPolynomial.T 1 * H := by
        dsimp [H, Ag, G]
        rw [← fallingCoeff_succ e r K]
        exact ih
      rw [fallingCoeff_succ e r (K + 1), fallingCoeff_succ e (r + 1) (K + 1),
        hAg, fallingCoeff_succ e r K, hH, hAf]
      have hcast : (((K + 1 + 1 : ℕ) : R0)) = ((K + 1 : ℕ) : R0) + 1 := by
        push_cast; ring
      rw [hcast]
      dsimp only [H, G, Ag] at *
      linear_combination (((K + 1 : ℕ) : R0) * LaurentPolynomial.T 1) * hH

/-- Coefficient bound enough to make the exponential sum for index `r` finite. -/
def coeffBound (f : LSer) (r : ℤ) : ℕ :=
  Int.toNat (max 0 (r - f.order)) + 1

theorem sub_lt_order_of_gt_coeffBound (f : LSer) (r : ℤ) {K : ℕ}
    (hK : coeffBound f r < K) : r - (K : ℤ) < f.order := by
  unfold coeffBound at hK
  have hnonneg : 0 ≤ max (0 : ℤ) (r - f.order) := le_max_left _ _
  have hto : ((Int.toNat (max 0 (r - f.order)) : ℕ) : ℤ) =
      max 0 (r - f.order) := Int.toNat_of_nonneg hnonneg
  have hKint : (Int.toNat (max 0 (r - f.order)) : ℤ) + 1 < (K : ℤ) := by
    exact_mod_cast hK
  by_cases hro : f.order ≤ r
  · have hmax : max (0 : ℤ) (r - f.order) = r - f.order := max_eq_right (by omega)
    rw [hmax] at hto
    omega
  · omega

theorem coeff_eq_zero_of_gt_coeffBound (f : LSer) (r : ℤ) {K : ℕ}
    (hK : coeffBound f r < K) : f.coeff (r - (K : ℤ)) = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  exact sub_lt_order_of_gt_coeffBound f r hK

theorem coeffBound_le_coeffBound (f : LSer) {r₁ r₂ : ℤ} (h : r₁ ≤ r₂) :
    coeffBound f r₁ ≤ coeffBound f r₂ := by
  unfold coeffBound
  have hmax : max (0 : ℤ) (r₁ - f.order) ≤ max (0 : ℤ) (r₂ - f.order) := by
    exact max_le_max le_rfl (by omega)
  have ha : 0 ≤ max (0 : ℤ) (r₁ - f.order) := le_max_left _ _
  have hb : 0 ≤ max (0 : ℤ) (r₂ - f.order) := le_trans ha hmax
  have ha' : ((Int.toNat (max 0 (r₁ - f.order)) : ℕ) : ℤ) =
      max 0 (r₁ - f.order) := Int.toNat_of_nonneg ha
  have hb' : ((Int.toNat (max 0 (r₂ - f.order)) : ℕ) : ℤ) =
      max 0 (r₂ - f.order) := Int.toNat_of_nonneg hb
  omega

/-- The coefficient sum defining the exponential of the derivation `Y`. -/
def expYCoeff (e : R0) (f : LSer) (r : ℤ) : R0 :=
  ∑ K ∈ Finset.range (coeffBound f r + 1),
    ratInvFact (H := H) K * fallingCoeff e r K * f.coeff (r - (K : ℤ))

@[simp] theorem coeffBound_eq_expY_bound (f : LSer) (r : ℤ) :
    coeffBound f r + 1 = Int.toNat (max 0 (r - f.order)) + 2 := by
  unfold coeffBound; omega

/-- The operator `e^Y` on Laurent series in `L⁻¹`, where `Y = z ∂_L + e/L`. -/
def expY (e : R0) (f : LSer) : LSer :=
  { coeff := expYCoeff e f
    isPWO_support' := by
      have hb : BddBelow (Function.support (expYCoeff e f)) := by
        refine ⟨f.order, ?_⟩
        intro r hr
        by_contra hnot
        have hr' : r < f.order := lt_of_not_ge hnot
        apply hr
        unfold expYCoeff
        have hmax : max (0 : ℤ) (r - f.order) = 0 := max_eq_left (by omega)
        have hcb : coeffBound f r = 1 := by unfold coeffBound; rw [hmax]; simp
        rw [hcb]
        apply Finset.sum_eq_zero
        intro K hK
        have hKle : K < 2 := Finset.mem_range.mp hK
        interval_cases K
        · simp [HahnSeries.coeff_eq_zero_of_lt_order hr']
        · have : r - ((1 : ℕ) : ℤ) < f.order := by omega
          have hcoef : f.coeff (r - 1) = 0 := by
            simpa using HahnSeries.coeff_eq_zero_of_lt_order (x := f) this
          simp [ratInvFact, hcoef]
      exact hb.isWF.isPWO }

@[simp] theorem expY_coeff (e : R0) (f : LSer) (r : ℤ) :
    (expY e f).coeff r = expYCoeff e f r := by
  simp [expY]

lemma sum_range_eq_of_zero_after {M : Type*} [AddCommMonoid M] {f : ℕ → M} {a b : ℕ}
    (hab : a ≤ b) (h : ∀ k, a < k → k ≤ b → f k = 0) :
    (∑ k ∈ Finset.range (b + 1), f k) = ∑ k ∈ Finset.range (a + 1), f k := by
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hab)) ?_).symm
  intro k hk hknot
  have hk_le_b : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_gt_a : a < k := by
    by_contra hle
    exact hknot (Finset.mem_range.mpr (by omega))
  exact h k hk_gt_a hk_le_b

theorem expYCoeff_eq_sum_of_bound (e : R0) (f : LSer) (r : ℤ) (B : ℕ)
    (hzero : ∀ K, B < K → f.coeff (r - (K : ℤ)) = 0) :
    expYCoeff e f r =
      ∑ K ∈ Finset.range (B + 1),
        ratInvFact (H := H) K * fallingCoeff e r K * f.coeff (r - (K : ℤ)) := by
  let term : ℕ → R0 := fun K =>
    ratInvFact (H := H) K * fallingCoeff e r K * f.coeff (r - (K : ℤ))
  let A := coeffBound f r
  let M := max A B
  have hA : A ≤ M := le_max_left _ _
  have hB : B ≤ M := le_max_right _ _
  have hdef : expYCoeff e f r = ∑ K ∈ Finset.range (A + 1), term K := rfl
  have h1 : (∑ K ∈ Finset.range (A + 1), term K) =
      ∑ K ∈ Finset.range (M + 1), term K := by
    refine (sum_range_eq_of_zero_after (f := term) (le_max_left A B) ?_).symm
    intro K hK _
    have hgt : coeffBound f r < K := by
      dsimp [A] at hK
      exact hK
    simp [term, coeff_eq_zero_of_gt_coeffBound f r hgt]
  have h2 : (∑ K ∈ Finset.range (B + 1), term K) =
      ∑ K ∈ Finset.range (M + 1), term K := by
    refine (sum_range_eq_of_zero_after (f := term) (le_max_right A B) ?_).symm
    intro K hK _
    have hcoef := hzero K hK
    simp [term, hcoef]
  rw [hdef, h1, ← h2]

theorem expY_zero (e : R0) : expY e 0 = 0 := by
  apply HahnSeries.ext
  funext r
  simp [expY_coeff, expYCoeff]

theorem expY_add (e : R0) (f g : LSer) : expY e (f + g) = expY e f + expY e g := by
  apply HahnSeries.ext
  funext r
  rw [HahnSeries.coeff_add, expY_coeff, expY_coeff, expY_coeff]
  let B := max (coeffBound f r) (coeffBound g r)
  have hf0 : ∀ K, B < K → f.coeff (r - (K : ℤ)) = 0 := by
    intro K hK
    apply coeff_eq_zero_of_gt_coeffBound f r
    exact lt_of_le_of_lt (le_max_left _ _) hK
  have hg0 : ∀ K, B < K → g.coeff (r - (K : ℤ)) = 0 := by
    intro K hK
    apply coeff_eq_zero_of_gt_coeffBound g r
    exact lt_of_le_of_lt (le_max_right _ _) hK
  have hfg0 : ∀ K, B < K → (f + g).coeff (r - (K : ℤ)) = 0 := by
    intro K hK
    rw [HahnSeries.coeff_add, hf0 K hK, hg0 K hK, add_zero]
  rw [expYCoeff_eq_sum_of_bound e f r B hf0,
      expYCoeff_eq_sum_of_bound e g r B hg0,
      expYCoeff_eq_sum_of_bound e (f + g) r B hfg0]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro K hK
  rw [HahnSeries.coeff_add]
  ring

theorem expY_smul (e : R0) (c : R0) (f : LSer) :
    expY e (c • f) = c • expY e f := by
  apply HahnSeries.ext
  funext r
  rw [HahnSeries.coeff_smul, expY_coeff, expY_coeff]
  let B := coeffBound f r
  have hf0 : ∀ K, B < K → f.coeff (r - (K : ℤ)) = 0 := by
    intro K hK; exact coeff_eq_zero_of_gt_coeffBound f r hK
  have hcf0 : ∀ K, B < K → (c • f).coeff (r - (K : ℤ)) = 0 := by
    intro K hK
    rw [HahnSeries.coeff_smul, hf0 K hK]
    simp
  rw [expYCoeff_eq_sum_of_bound e f r B hf0,
      expYCoeff_eq_sum_of_bound e (c • f) r B hcf0]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  rw [HahnSeries.coeff_smul]
  simp only [smul_eq_mul]
  ring

/-- `Y = z ∂_L + e/L` on Laurent series in `L⁻¹`. -/
def yOp (e : R0) (f : LSer) : LSer :=
  { coeff := fun r =>
      (e - (((r - 1 : ℤ)) : R0) * LaurentPolynomial.T 1) * f.coeff (r - 1)
    isPWO_support' := by
      have hb : BddBelow (Function.support (fun r : ℤ =>
          (e - (((r - 1 : ℤ)) : R0) * LaurentPolynomial.T 1) * f.coeff (r - 1))) := by
        refine ⟨f.order + 1, ?_⟩
        intro r hr
        by_contra hnot
        have hr' : r < f.order + 1 := by omega
        have hcoef : f.coeff (r - 1) = 0 := by
          apply HahnSeries.coeff_eq_zero_of_lt_order
          omega
        apply hr
        simp [hcoef]
      exact hb.isWF.isPWO }

@[simp] theorem yOp_coeff (e : R0) (f : LSer) (r : ℤ) :
    (yOp e f).coeff r =
      (e - (((r - 1 : ℤ)) : R0) * LaurentPolynomial.T 1) * f.coeff (r - 1) := by
  simp [yOp]

/-- `e^Y` as an `H[z,z⁻¹]`-linear map. -/
def expYLinear (e : R0) : LSer →ₗ[R0] LSer where
  toFun := expY e
  map_add' := fun f g => expY_add e f g
  map_smul' := fun c f => expY_smul e c f

/-- `Y` as an `H[z,z⁻¹]`-linear map. -/
def yLinear (e : R0) : LSer →ₗ[R0] LSer where
  toFun := yOp e
  map_add' := by
    intro f g
    apply HahnSeries.ext
    funext r
    simp [yOp, HahnSeries.coeff_add, mul_add]
  map_smul' := by
    intro c f
    apply HahnSeries.ext
    funext r
    simp [yOp, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_left_comm]

/-- The operator `P(Y) = e^Y - 1 - Y`. -/
def pLinear (e : R0) : LSer →ₗ[R0] LSer :=
  expYLinear e - (LinearMap.id : LSer →ₗ[R0] LSer) - yLinear e

theorem pLinear_apply (e : R0) (f : LSer) :
    pLinear e f = expY e f - f - yOp e f := by
  simp [pLinear, expYLinear, yLinear, expY, yOp]

theorem pLinear_coeff (e : R0) (f : LSer) (r : ℤ) :
    (pLinear e f).coeff r =
      expYCoeff e f r - f.coeff r -
        (e - (((r - 1 : ℤ)) : R0) * LaurentPolynomial.T 1) * f.coeff (r - 1) := by
  rw [pLinear_apply]
  simp [expY_coeff, yOp, HahnSeries.coeff_sub]

lemma sum_range_eq_first_two_add_ite {M : Type*} [AddCommMonoid M] (f : ℕ → M) {B : ℕ}
    (hB : 1 ≤ B) :
    (∑ K ∈ Finset.range (B + 1), f K) =
      f 0 + f 1 + ∑ K ∈ Finset.range (B + 1), (if 2 ≤ K then f K else 0) := by
  induction B with
  | zero => omega
  | succ B ih =>
      cases B with
      | zero => simp [Finset.sum_range_succ]
      | succ B =>
          have hB1 : 1 ≤ B + 1 := by omega
          have ih' := ih hB1
          rw [Finset.sum_range_succ (fun K => f K) (B + 2),
              Finset.sum_range_succ (fun K => if 2 ≤ K then f K else 0) (B + 2),
              ih']
          have h2 : 2 ≤ B + 2 := by omega
          simp only [h2, if_true]
          simp only [add_assoc]

theorem pLinear_coeff_eq_sum (e : R0) (f : LSer) (r : ℤ) :
    (pLinear e f).coeff r =
      ∑ K ∈ Finset.range (coeffBound f r + 1),
        if 2 ≤ K then
          ratInvFact (H := H) K * fallingCoeff e r K * f.coeff (r - (K : ℤ))
        else 0 := by
  rw [pLinear_coeff]
  have hB : 1 ≤ coeffBound f r := by unfold coeffBound; omega
  rw [expYCoeff_eq_sum_of_bound e f r (coeffBound f r)
    (fun K hK => coeff_eq_zero_of_gt_coeffBound f r hK)]
  rw [sum_range_eq_first_two_add_ite (fun K =>
      ratInvFact (H := H) K * fallingCoeff e r K * f.coeff (r - (K : ℤ))) hB]
  have h0 : ratInvFact (H := H) 0 * fallingCoeff e r 0 *
      f.coeff (r - ((0 : ℕ) : ℤ)) = f.coeff r := by
    simp
  have h1 : ratInvFact (H := H) 1 * fallingCoeff e r 1 *
      f.coeff (r - ((1 : ℕ) : ℤ)) =
      (e - (((r - 1 : ℤ)) : R0) * LaurentPolynomial.T 1) * f.coeff (r - 1) := by
    simp [ratInvFact, fallingCoeff]
  rw [h0, h1]
  ring

theorem pLinear_coeff_eq_zero_of_lt (e : R0) (f : LSer) (N : ℤ)
    (hf : ∀ j, j < N → f.coeff j = 0) :
    ∀ r, r < N + 2 → (pLinear e f).coeff r = 0 := by
  intro r hr
  rw [pLinear_coeff_eq_sum]
  apply Finset.sum_eq_zero
  intro K hK
  by_cases h2 : 2 ≤ K
  · rw [if_pos h2]
    have hzero : f.coeff (r - (K : ℤ)) = 0 := by
      apply hf
      omega
    simp [hzero]
  · rw [if_neg h2]

/-- Iterated powers of `P(Y)`. -/
def pPow (e : R0) : ℕ → LSer →ₗ[R0] LSer
  | 0 => LinearMap.id
  | m + 1 => (pLinear e).comp (pPow e m)

@[simp] theorem pPow_zero (e : R0) : pPow e 0 = LinearMap.id := by
  simp [pPow]

@[simp] theorem pPow_succ (e : R0) (m : ℕ) :
    pPow e (m + 1) = (pLinear e).comp (pPow e m) := by
  simp [pPow]

@[simp] theorem pPow_apply_succ (e : R0) (m : ℕ) (f : LSer) :
    (pPow e (m + 1)) f = pLinear e ((pPow e m) f) := by
  simp [pPow]

theorem pPow_coeff_eq_zero_of_lt (e : R0) (m : ℕ) (f : LSer) (N : ℤ)
    (hf : ∀ j, j < N → f.coeff j = 0) :
    ∀ r, r < N + 2 * (m : ℤ) → ((pPow e m) f).coeff r = 0 := by
  induction m with
  | zero =>
      intro r hr
      simp only [pPow_zero, LinearMap.id_apply, Nat.cast_zero, mul_zero, add_zero] at hr
      exact hf r hr
  | succ m ih =>
      intro r hr
      rw [pPow_apply_succ]
      have hg : ∀ j, j < N + 2 * (m : ℤ) → ((pPow e m) f).coeff j = 0 := ih
      have hstep := pLinear_coeff_eq_zero_of_lt e ((pPow e m) f) (N + 2 * (m : ℤ)) hg r ?_
      · exact hstep
      · push_cast at hr ⊢
        omega

theorem pPow_coeff_eq_zero_of_lt_order (e : R0) (m : ℕ) (f : LSer) {r : ℤ}
    (hr : r < f.order + 2 * (m : ℤ)) : ((pPow e m) f).coeff r = 0 := by
  apply pPow_coeff_eq_zero_of_lt e m f f.order
  · intro j hj; exact HahnSeries.coeff_eq_zero_of_lt_order hj
  · exact hr

/-- The operator `R`: evaluate `exp(S (e^Y - 1 - Y)/z)` at `L = S`. -/
def divisorRCoeff (e : R0) (f : LSer) (p : ℤ) : R0 :=
  ∑ m ∈ Finset.range (coeffBound f p + 1),
    ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
      ((pPow e m) f).coeff (p + (m : ℤ))

def divisorR (e : R0) (f : LSer) : LSer :=
  { coeff := divisorRCoeff e f
    isPWO_support' := by
      have hb : BddBelow (Function.support (divisorRCoeff e f)) := by
        refine ⟨f.order, ?_⟩
        intro p hp
        by_contra hnot
        have hp' : p < f.order := lt_of_not_ge hnot
        apply hp
        unfold divisorRCoeff
        have hmax : max (0 : ℤ) (p - f.order) = 0 := max_eq_left (by omega)
        have hcb : coeffBound f p = 1 := by unfold coeffBound; rw [hmax]; simp
        rw [hcb]
        apply Finset.sum_eq_zero
        intro m hm
        have hmle : m < 2 := Finset.mem_range.mp hm
        interval_cases m
        · simp [HahnSeries.coeff_eq_zero_of_lt_order hp']
        · have hlt : p + ((1 : ℕ) : ℤ) < f.order + 2 * ((1 : ℕ) : ℤ) := by
            norm_num; omega
          have hzero : ((pPow e 1) f).coeff (p + ((1 : ℕ) : ℤ)) = 0 :=
            pPow_coeff_eq_zero_of_lt_order e 1 f hlt
          have hzero' : ((pLinear e) f).coeff (p + 1) = 0 := by
            simpa using hzero
          simp [hzero']
      exact hb.isWF.isPWO }

@[simp] theorem divisorR_coeff (e : R0) (f : LSer) (p : ℤ) :
    (divisorR e f).coeff p = divisorRCoeff e f p := by
  simp [divisorR]

theorem lt_order_add_of_gt_coeffBound (f : LSer) (p : ℤ) {m : ℕ}
    (hm : coeffBound f p < m) : p < f.order + (m : ℤ) := by
  unfold coeffBound at hm
  have hnonneg : 0 ≤ max (0 : ℤ) (p - f.order) := le_max_left _ _
  have hto : ((Int.toNat (max 0 (p - f.order)) : ℕ) : ℤ) =
      max 0 (p - f.order) := Int.toNat_of_nonneg hnonneg
  have hmint : (Int.toNat (max 0 (p - f.order)) : ℤ) + 1 < (m : ℤ) := by
    exact_mod_cast hm
  by_cases hpo : f.order ≤ p
  · have hmax : max (0 : ℤ) (p - f.order) = p - f.order := max_eq_right (by omega)
    rw [hmax] at hto
    omega
  · omega

theorem divisorR_term_eq_zero_of_gt_bound (e : R0) (f : LSer) (p : ℤ) {m : ℕ}
    (hm : coeffBound f p < m) :
    ((pPow e m) f).coeff (p + (m : ℤ)) = 0 := by
  apply pPow_coeff_eq_zero_of_lt_order e m f
  have hp := lt_order_add_of_gt_coeffBound f p hm
  omega

theorem divisorRCoeff_eq_sum_of_bound (e : R0) (f : LSer) (p : ℤ) (B : ℕ)
    (hzero : ∀ m, B < m → ((pPow e m) f).coeff (p + (m : ℤ)) = 0) :
    divisorRCoeff e f p =
      ∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) f).coeff (p + (m : ℤ)) := by
  let term : ℕ → R0 := fun m => ratInvFact (H := H) m *
    LaurentPolynomial.T (-(m : ℤ)) * ((pPow e m) f).coeff (p + (m : ℤ))
  let A := coeffBound f p
  have hdef : divisorRCoeff e f p = ∑ m ∈ Finset.range (A + 1), term m := rfl
  have hzeroA : ∀ m, A < m → term m = 0 := by
    intro m hm
    simp [term, divisorR_term_eq_zero_of_gt_bound e f p hm]
  have hstep1 : (∑ m ∈ Finset.range (A + 1), term m) =
      ∑ m ∈ Finset.range (max A B + 1), term m := by
    revert hzeroA
    exact fun h => (sum_range_eq_of_zero_after (f := term) (le_max_left A B) (by
      intro m hm1 hm2; apply h m hm1)).symm
  have hstep2 : (∑ m ∈ Finset.range (B + 1), term m) =
      ∑ m ∈ Finset.range (max A B + 1), term m := by
    exact (sum_range_eq_of_zero_after (f := term) (le_max_right A B) (by
      intro m hm1 hm2
      have hcoef := hzero m hm1
      simp [term, hcoef])).symm
  rw [hdef, hstep1, ← hstep2]

theorem divisorR_add (e : R0) (f g : LSer) :
    divisorR e (f + g) = divisorR e f + divisorR e g := by
  apply HahnSeries.ext
  funext p
  rw [HahnSeries.coeff_add, divisorR_coeff, divisorR_coeff, divisorR_coeff]
  let B := max (coeffBound f p) (coeffBound g p)
  have hf0 : ∀ m, B < m → ((pPow e m) f).coeff (p + (m : ℤ)) = 0 := by
    intro m hm
    apply divisorR_term_eq_zero_of_gt_bound e f p
    exact lt_of_le_of_lt (le_max_left _ _) hm
  have hg0 : ∀ m, B < m → ((pPow e m) g).coeff (p + (m : ℤ)) = 0 := by
    intro m hm
    apply divisorR_term_eq_zero_of_gt_bound e g p
    exact lt_of_le_of_lt (le_max_right _ _) hm
  have hfg0 : ∀ m, B < m → ((pPow e m) (f + g)).coeff (p + (m : ℤ)) = 0 := by
    intro m hm
    rw [map_add]
    simp only [LinearMap.add_apply, HahnSeries.coeff_add, hf0 m hm, hg0 m hm, add_zero]
  rw [divisorRCoeff_eq_sum_of_bound e f p B hf0,
      divisorRCoeff_eq_sum_of_bound e g p B hg0,
      divisorRCoeff_eq_sum_of_bound e (f + g) p B hfg0]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_add]
  simp only [HahnSeries.coeff_add]
  ring

theorem divisorR_smul (e : R0) (c : R0) (f : LSer) :
    divisorR e (c • f) = c • divisorR e f := by
  apply HahnSeries.ext
  funext p
  rw [HahnSeries.coeff_smul, divisorR_coeff, divisorR_coeff]
  let B := coeffBound f p
  have hf0 : ∀ m, B < m → ((pPow e m) f).coeff (p + (m : ℤ)) = 0 := by
    intro m hm; exact divisorR_term_eq_zero_of_gt_bound e f p hm
  have hcf0 : ∀ m, B < m → ((pPow e m) (c • f)).coeff (p + (m : ℤ)) = 0 := by
    intro m hm
    rw [map_smul]
    simp only [HahnSeries.coeff_smul]
    have hcoef := hf0 m hm
    simp only [hcoef, smul_zero]
  rw [divisorRCoeff_eq_sum_of_bound e f p B hf0,
      divisorRCoeff_eq_sum_of_bound e (c • f) p B hcf0]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_smul]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  ring

/-- `R` as an `H[z,z⁻¹]`-linear map. -/
def divisorRLinear (e : R0) : LSer →ₗ[R0] LSer where
  toFun := divisorR e
  map_add' := divisorR_add e
  map_smul' := divisorR_smul e

theorem divisorR_coeff_eq_zero_of_forall_le (e : R0) (f : LSer) (p : ℤ)
    (hf : ∀ j, j ≤ p → f.coeff j = 0) : (divisorR e f).coeff p = 0 := by
  rw [divisorR_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  have hterm : ((pPow e m) f).coeff (p + (m : ℤ)) = 0 := by
    apply pPow_coeff_eq_zero_of_lt e m f (p + 1)
    · intro j hj; exact hf j (by omega)
    · push_cast; omega
  simp [hterm]

theorem divisorR_congr_of_forall_le (e : R0) (f g : LSer) (p : ℤ)
    (hfg : ∀ j, j ≤ p → f.coeff j = g.coeff j) :
    (divisorR e f).coeff p = (divisorR e g).coeff p := by
  have hzero : ∀ j, j ≤ p → (f - g).coeff j = 0 := by
    intro j hj
    rw [HahnSeries.coeff_sub, hfg j hj, sub_self]
  have h0 := divisorR_coeff_eq_zero_of_forall_le e (f - g) p hzero
  have hsub : divisorR e (f - g) = divisorR e f - divisorR e g := by
    exact map_sub (divisorRLinear e) f g
  have hcoeff : (divisorR e f).coeff p - (divisorR e g).coeff p = 0 := by
    rw [← HahnSeries.coeff_sub, ← hsub]
    exact h0
  exact sub_eq_zero.mp hcoeff

/-- Multiplication by the series `L = single (-1) 1`. -/
def mulL (f : LSer) : LSer := HahnSeries.single (-1) (1 : R0) * f

@[simp] theorem mulL_coeff (f : LSer) (r : ℤ) :
    (mulL f).coeff r = f.coeff (r + 1) := by
  unfold mulL
  rw [HahnSeries.coeff_single_mul, one_mul]
  have h : r - (-1 : ℤ) = r + 1 := by ring
  rw [h]

theorem mulL_add (f g : LSer) : mulL (f + g) = mulL f + mulL g := by
  unfold mulL; rw [mul_add]

theorem mulL_smul (c : R0) (f : LSer) : mulL (c • f) = c • mulL f := by
  apply HahnSeries.ext
  funext r
  simp [mulL_coeff, HahnSeries.coeff_smul]

-- The main operator identities (a), (b), (c) are proved below.

theorem ratInvFact_succ_mul (n : ℕ) :
    ratInvFact (H := H) (n + 1) * ((n + 1 : ℕ) : R0) = ratInvFact (H := H) n := by
  unfold ratInvFact
  have hq : (((n + 1).factorial : ℚ)⁻¹) * ((n + 1 : ℕ) : ℚ) =
      ((n.factorial : ℚ)⁻¹) := by
    rw [Nat.factorial_succ]
    push_cast
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [h1, h2]
  have hmap : (((n + 1 : ℕ) : R0)) = algebraMap ℚ R0 ((n + 1 : ℕ) : ℚ) := by
    simp
  rw [hmap, ← map_mul, hq]

lemma sum_range_eq_zero_add_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (B : ℕ) :
    (∑ m ∈ Finset.range (B + 1), f m) = f 0 + ∑ n ∈ Finset.range B, f (n + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [Finset.sum_range_succ (f := f) (B + 1),
          Finset.sum_range_succ (fun n => f (n + 1)) B, ih]
      simp only [add_assoc]

lemma sum_expY_step (e : R0) (r : ℤ) (B : ℕ) (g : ℕ → R0) :
    (∑ K ∈ Finset.range (B + 1), ratInvFact (H := H) K * fallingCoeff e r K * g K) =
      (∑ K ∈ Finset.range (B + 1),
        ratInvFact (H := H) K * fallingCoeff e (r + 1) K * g K) +
      LaurentPolynomial.T 1 *
        (∑ K ∈ Finset.range (B + 1),
          ratInvFact (H := H) K * fallingCoeff e r K * g (K + 1)) -
      LaurentPolynomial.T 1 * ratInvFact (H := H) B * fallingCoeff e r B * g (B + 1) := by
  induction B with
  | zero =>
      simp [fallingCoeff]
  | succ B ih =>
      rw [Finset.sum_range_succ (fun K => ratInvFact (H := H) K * fallingCoeff e r K * g K) (B + 1),
          Finset.sum_range_succ (fun K =>
            ratInvFact (H := H) K * fallingCoeff e (r + 1) K * g K) (B + 1),
          Finset.sum_range_succ (fun K =>
            ratInvFact (H := H) K * fallingCoeff e r K * g (K + 1)) (B + 1),
          ih]
      rw [fallingCoeff_shift e r B]
      have hweight : ratInvFact (H := H) (B + 1) *
          (((B + 1 : ℕ) : R0) * LaurentPolynomial.T 1) =
          LaurentPolynomial.T 1 * ratInvFact (H := H) B := by
        rw [← ratInvFact_succ_mul (H := H) B]
        ring
      linear_combination (fallingCoeff e r B * g (B + 1)) * hweight

theorem expY_mulL_coeff (e : R0) (f : LSer) (r : ℤ) :
    (expY e (mulL f)).coeff r =
      (expY e f).coeff (r + 1) +
        LaurentPolynomial.T 1 * (expY e f).coeff r := by
  let B := coeffBound f (r + 1)
  let g : ℕ → R0 := fun J => f.coeff (r + 1 - (J : ℤ))
  have hg : g (B + 1) = 0 := by
    dsimp [g, B]
    exact coeff_eq_zero_of_gt_coeffBound f (r + 1) (Nat.lt_succ_self _)
  have hmul : expYCoeff e (mulL f) r =
      ∑ K ∈ Finset.range (B + 1),
        ratInvFact (H := H) K * fallingCoeff e r K * g K := by
    rw [expYCoeff_eq_sum_of_bound e (mulL f) r B ?_]
    · apply Finset.sum_congr rfl
      intro K hK
      have hcoef : (mulL f).coeff (r - (K : ℤ)) = g K := by
        rw [mulL_coeff]
        dsimp [g]
        congr 1
        ring
      rw [hcoef]
    · intro K hK
      rw [mulL_coeff]
      have harg : r - (K : ℤ) + 1 = r + 1 - (K : ℤ) := by ring
      rw [harg]
      exact coeff_eq_zero_of_gt_coeffBound f (r + 1) (by dsimp [B] at hK; exact hK)
  have hf1 : expYCoeff e f (r + 1) =
      ∑ K ∈ Finset.range (B + 1),
        ratInvFact (H := H) K * fallingCoeff e (r + 1) K * g K := by
    simpa [g] using expYCoeff_eq_sum_of_bound e f (r + 1) B
      (fun K hK => coeff_eq_zero_of_gt_coeffBound f (r + 1) (by dsimp [B] at hK; exact hK))
  have hf0 : expYCoeff e f r =
      ∑ K ∈ Finset.range (B + 1),
        ratInvFact (H := H) K * fallingCoeff e r K * g (K + 1) := by
    rw [expYCoeff_eq_sum_of_bound e f r B ?_]
    · apply Finset.sum_congr rfl
      intro K hK
      dsimp [g]
      have harg : r + 1 - ((K : ℤ) + 1) = r - (K : ℤ) := by ring
      rw [harg]
    · intro K hK
      have hle : coeffBound f r ≤ B := by
        dsimp [B]
        exact coeffBound_le_coeffBound f (by omega : r ≤ r + 1)
      have hK' : coeffBound f r < K := lt_of_le_of_lt hle hK
      exact coeff_eq_zero_of_gt_coeffBound f r hK'
  rw [show (expY e (mulL f)).coeff r = expYCoeff e (mulL f) r by simp,
      show (expY e f).coeff (r + 1) = expYCoeff e f (r + 1) by simp,
      show (expY e f).coeff r = expYCoeff e f r by simp,
      hmul, hf1, hf0]
  have hstep := sum_expY_step e r B g
  rw [hg] at hstep
  simp only [mul_zero, sub_zero] at hstep
  rw [hstep]

theorem expY_mulL (e : R0) (f : LSer) :
    expY e (mulL f) =
      mulL (expY e f) + (LaurentPolynomial.T 1 : R0) • expY e f := by
  apply HahnSeries.ext
  funext r
  rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, mulL_coeff]
  simp only [smul_eq_mul]
  exact expY_mulL_coeff e f r

theorem yOp_expY (e : R0) (f : LSer) :
    yOp e (expY e f) = expY e (yOp e f) := by
  apply HahnSeries.ext
  funext r
  let B := coeffBound f r
  let T : R0 := LaurentPolynomial.T (1 : ℤ)
  have hleft : (yOp e (expY e f)).coeff r =
      ∑ K ∈ Finset.range (B + 1),
        ratInvFact (H := H) K *
          ((e - (((r - 1 : ℤ)) : R0) * T) * fallingCoeff e (r - 1) K) *
          f.coeff (r - 1 - (K : ℤ)) := by
    rw [yOp_coeff]
    have hbound : expY e f = expY e f := rfl
    rw [show (expY e f).coeff (r - 1) = expYCoeff e f (r - 1) by simp]
    rw [expYCoeff_eq_sum_of_bound e f (r - 1) B ?_]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K hK
      ring
    · intro K hK
      have hle : coeffBound f (r - 1) ≤ B := by
        dsimp [B]
        exact coeffBound_le_coeffBound f (by omega : r - 1 ≤ r)
      exact coeff_eq_zero_of_gt_coeffBound f (r - 1) (lt_of_le_of_lt hle hK)
  have hright : (expY e (yOp e f)).coeff r =
      ∑ K ∈ Finset.range (B + 1),
        ratInvFact (H := H) K * fallingCoeff e r K *
          ((e - (((r - (K : ℤ) - 1 : ℤ)) : R0) * T) *
            f.coeff (r - (K : ℤ) - 1)) := by
    rw [show (expY e (yOp e f)).coeff r = expYCoeff e (yOp e f) r by simp]
    rw [expYCoeff_eq_sum_of_bound e (yOp e f) r B ?_]
    · apply Finset.sum_congr rfl
      intro K hK
      rw [yOp_coeff]
    · intro K hK
      rw [yOp_coeff]
      have hlt := sub_lt_order_of_gt_coeffBound f r (by dsimp [B] at hK; exact hK)
      have hcoef : f.coeff (r - (K : ℤ) - 1) = 0 := by
        apply HahnSeries.coeff_eq_zero_of_lt_order
        omega
      simp [hcoef]
  rw [hleft, hright]
  apply Finset.sum_congr rfl
  intro K hK
  rw [← fallingCoeff_succ_left e r K, fallingCoeff_succ e r K]
  have hcast : (((r - (K : ℤ) - 1 : ℤ)) : R0) =
      (((r - 1 - (K : ℤ) : ℤ)) : R0) := by
    congr 1; ring
  rw [hcast]
  dsimp only [T] at *
  ring

theorem pLinear_mulL (e : R0) (f : LSer) :
    pLinear e (mulL f) =
      mulL (pLinear e f) +
        (LaurentPolynomial.T 1 : R0) • (expY e f - f) := by
  apply HahnSeries.ext
  funext r
  rw [HahnSeries.coeff_add, HahnSeries.coeff_smul]
  rw [pLinear_apply, pLinear_apply]
  simp only [HahnSeries.coeff_sub, expY_mulL_coeff, yOp_coeff, mulL_coeff,
    HahnSeries.coeff_smul, smul_eq_mul]
  have h1 : r - 1 + 1 = r := by ring
  have h2 : r + 1 - 1 = r := by ring
  simp only [h1, h2]
  have hcast : (((r - 1 : ℤ)) : R0) = (((r : ℤ)) : R0) - 1 := by
    push_cast; ring
  rw [hcast]
  ring

theorem yOp_pLinear (e : R0) (f : LSer) :
    yOp e (pLinear e f) = pLinear e (yOp e f) := by
  have hy : ∀ a b : LSer, yOp e (a - b) = yOp e a - yOp e b := by
    intro a b
    have := (yLinear e).map_sub a b
    simpa [yLinear] using this
  rw [pLinear_apply e f, pLinear_apply e (yOp e f), hy, hy, yOp_expY]

theorem expY_pLinear (e : R0) (f : LSer) :
    expY e (pLinear e f) = pLinear e (expY e f) := by
  have he : ∀ a b : LSer, expY e (a - b) = expY e a - expY e b := by
    intro a b
    have := (expYLinear e).map_sub a b
    simpa [expYLinear] using this
  rw [pLinear_apply e f, pLinear_apply e (expY e f), he, he, yOp_expY]

theorem yOp_pPow (e : R0) (m : ℕ) (f : LSer) :
    yOp e ((pPow e m) f) = (pPow e m) (yOp e f) := by
  induction m with
  | zero => simp [pPow]
  | succ m ih =>
      rw [pPow_apply_succ, yOp_pLinear, ih, pPow_apply_succ]

theorem expY_pPow (e : R0) (m : ℕ) (f : LSer) :
    expY e ((pPow e m) f) = (pPow e m) (expY e f) := by
  induction m with
  | zero => simp [pPow]
  | succ m ih =>
      rw [pPow_apply_succ, expY_pLinear, ih, pPow_apply_succ]

theorem pLinear_pPow (e : R0) (m : ℕ) (f : LSer) :
    pLinear e ((pPow e m) f) = (pPow e m) (pLinear e f) := by
  induction m with
  | zero => simp [pPow]
  | succ m ih =>
      rw [pPow_apply_succ e m f, pPow_apply_succ e m (pLinear e f), ← ih]

theorem pPow_mulL_succ (e : R0) (m : ℕ) (f : LSer) :
    (pPow e (m + 1)) (mulL f) =
      mulL ((pPow e (m + 1)) f) +
        ((((m + 1 : ℕ) : R0) * LaurentPolynomial.T 1) •
          ((pPow e m) (expY e f - f))) := by
  induction m with
  | zero =>
      rw [pPow_apply_succ e 0 (mulL f), pPow_zero, LinearMap.id_apply]
      rw [pLinear_mulL e f]
      simp [pPow]
  | succ m ih =>
      rw [pPow_apply_succ e (m + 1) (mulL f), ih]
      rw [map_add, map_smul, pLinear_mulL]
      have hX : pLinear e ((pPow e (m + 1)) f) = (pPow e (m + 2)) f := by
        rw [pPow_apply_succ e (m + 1) f]
      have hY : pLinear e ((pPow e m) (expY e f - f)) =
          (pPow e (m + 1)) (expY e f - f) := by
        rw [pPow_apply_succ e m (expY e f - f)]
      have hEX : expY e ((pPow e (m + 1)) f) - (pPow e (m + 1)) f =
          (pPow e (m + 1)) (expY e f - f) := by
        rw [expY_pPow, map_sub]
      rw [hX, hY, hEX]
      rw [add_assoc, ← add_smul]
      have hcoef' : (LaurentPolynomial.T 1 : R0) +
            ((m + 1 : ℕ) : R0) * LaurentPolynomial.T 1 =
          ((m + 1 + 1 : ℕ) : R0) * LaurentPolynomial.T 1 := by
        push_cast; ring
      rw [hcoef']

theorem weight_succ_mul (n : ℕ) :
    ratInvFact (H := H) (n + 1) * LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
      (((n + 1 : ℕ) : R0) * LaurentPolynomial.T 1) =
    ratInvFact (H := H) n * LaurentPolynomial.T (-(n : ℤ)) := by
  have hf : ratInvFact (H := H) (n + 1) * ((n + 1 : ℕ) : R0) =
      ratInvFact (H := H) n := ratInvFact_succ_mul n
  have hT : (LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) : R0) * LaurentPolynomial.T 1 =
      (LaurentPolynomial.T (-(n : ℤ)) : R0) := by
    rw [← LaurentPolynomial.T_add]
    congr 1
    push_cast
    ring
  calc
    ratInvFact (H := H) (n + 1) * LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
        (((n + 1 : ℕ) : R0) * LaurentPolynomial.T 1)
      = (ratInvFact (H := H) (n + 1) * ((n + 1 : ℕ) : R0)) *
          (LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) * LaurentPolynomial.T 1) := by ring
    _ = ratInvFact (H := H) n * LaurentPolynomial.T (-(n : ℤ)) := by rw [hf, hT]

theorem divisorR_mulL (e : R0) (f : LSer) :
    divisorR e (mulL f) = mulL (divisorR e (expY e f)) := by
  apply HahnSeries.ext
  funext p
  rw [divisorR_coeff, mulL_coeff, divisorR_coeff]
  let Ef := expY e f
  let h : LSer := Ef - f
  let B := max (max (coeffBound f (p + 1)) (coeffBound f p))
      (coeffBound Ef (p + 1)) + 1
  have hBf1 : coeffBound f (p + 1) < B := by
    dsimp [B]
    have := le_max_left (coeffBound f (p + 1)) (coeffBound f p)
    have := le_max_left (max (coeffBound f (p + 1)) (coeffBound f p))
      (coeffBound Ef (p + 1))
    omega
  have hBf0 : coeffBound f p < B := by
    dsimp [B]
    have h1 := le_max_right (coeffBound f (p + 1)) (coeffBound f p)
    have h2 := le_max_left (max (coeffBound f (p + 1)) (coeffBound f p))
      (coeffBound Ef (p + 1))
    omega
  have hBE : coeffBound Ef (p + 1) < B := by
    dsimp [B]
    have h1 := le_max_right (max (coeffBound f (p + 1)) (coeffBound f p))
      (coeffBound Ef (p + 1))
    omega
  have hzeroL : ∀ m, B < m → ((pPow e m) (mulL f)).coeff (p + (m : ℤ)) = 0 := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hmnB : max (max (coeffBound f (p + 1)) (coeffBound f p))
        (coeffBound Ef (p + 1)) < n := by dsimp [B] at hm; omega
    have hnf : coeffBound f (p + 1) < n + 1 := by
      have h1 := le_max_left (coeffBound f (p + 1)) (coeffBound f p)
      have h2 := le_max_left (max (coeffBound f (p + 1)) (coeffBound f p))
        (coeffBound Ef (p + 1))
      omega
    have hne : coeffBound Ef (p + 1) < n + 1 := by
      have h1 := le_max_right (max (coeffBound f (p + 1)) (coeffBound f p))
        (coeffBound Ef (p + 1))
      omega
    rw [pPow_mulL_succ e n f]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, mulL_coeff]
    have h1 : ((pPow e (n + 1)) f).coeff (p + ((n + 1 : ℕ) : ℤ) + 1) = 0 := by
      have hidx : p + ((n + 1 : ℕ) : ℤ) + 1 = (p + 1) + ((n + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hidx]
      exact divisorR_term_eq_zero_of_gt_bound e f (p + 1) hnf
    have h2 : ((pPow e n) (expY e f - f)).coeff (p + ((n + 1 : ℕ) : ℤ)) = 0 := by
      have hidx : p + ((n + 1 : ℕ) : ℤ) = (p + 1) + (n : ℤ) := by
        push_cast; ring
      rw [hidx]
      have hsub : (pPow e n) (expY e f - f) = (pPow e n) Ef - (pPow e n) f := by
        dsimp [Ef]
        exact map_sub (pPow e n) (expY e f) f
      rw [hsub, HahnSeries.coeff_sub]
      have hE : ((pPow e n) Ef).coeff ((p + 1) + (n : ℤ)) = 0 :=
        divisorR_term_eq_zero_of_gt_bound e Ef (p + 1)
          (lt_of_le_of_lt (le_max_right _ _) hmnB)
      have hf : ((pPow e n) f).coeff ((p + 1) + (n : ℤ)) = 0 := by
        have h1 : coeffBound f (p + 1) ≤
            max (coeffBound f (p + 1)) (coeffBound f p) := le_max_left _ _
        have h2 : max (coeffBound f (p + 1)) (coeffBound f p) ≤
            max (max (coeffBound f (p + 1)) (coeffBound f p))
              (coeffBound Ef (p + 1)) := le_max_left _ _
        exact divisorR_term_eq_zero_of_gt_bound e f (p + 1)
          (lt_of_le_of_lt (le_trans h1 h2) hmnB)
      rw [hE, hf, sub_zero]
    simp only [h1, h2, smul_zero, add_zero]
  have hzeroR : ∀ m, B < m →
      ((pPow e m) Ef).coeff (p + 1 + (m : ℤ)) = 0 := by
    intro m hm
    have hidx : p + 1 + (m : ℤ) = (p + 1) + (m : ℤ) := by ring
    rw [hidx]
    apply divisorR_term_eq_zero_of_gt_bound e Ef (p + 1)
    have hmB : max (max (coeffBound f (p + 1)) (coeffBound f p))
        (coeffBound Ef (p + 1)) < m := by dsimp [B] at hm; omega
    exact lt_of_le_of_lt (le_max_right _ _) hmB
  rw [divisorRCoeff_eq_sum_of_bound e (mulL f) p B hzeroL,
      divisorRCoeff_eq_sum_of_bound e Ef (p + 1) B hzeroR]
  have hterm0 :
      ratInvFact (H := H) 0 * LaurentPolynomial.T (-((0 : ℕ) : ℤ)) *
        ((pPow e 0) (mulL f)).coeff (p + ((0 : ℕ) : ℤ)) =
      ratInvFact (H := H) 0 * LaurentPolynomial.T (-((0 : ℕ) : ℤ)) *
        ((pPow e 0) f).coeff (p + 1 + ((0 : ℕ) : ℤ)) := by
    simp [pPow, mulL_coeff]
  have hGB :
      ratInvFact (H := H) B * LaurentPolynomial.T (-(B : ℤ)) *
        ((pPow e B) h).coeff (p + 1 + (B : ℤ)) = 0 := by
    have hzeroB : ((pPow e B) h).coeff (p + 1 + (B : ℤ)) = 0 := by
      have hsub : (pPow e B) h = (pPow e B) Ef - (pPow e B) f := by
        dsimp [h]
        exact map_sub (pPow e B) Ef f
      rw [hsub, HahnSeries.coeff_sub]
      have hE : ((pPow e B) Ef).coeff (p + 1 + (B : ℤ)) = 0 := by
        have hidx : p + 1 + (B : ℤ) = (p + 1) + (B : ℤ) := by ring
        rw [hidx]
        exact divisorR_term_eq_zero_of_gt_bound e Ef (p + 1) hBE
      have hf : ((pPow e B) f).coeff (p + 1 + (B : ℤ)) = 0 := by
        have hidx : p + 1 + (B : ℤ) = (p + 1) + (B : ℤ) := by ring
        rw [hidx]
        exact divisorR_term_eq_zero_of_gt_bound e f (p + 1) hBf1
      rw [hE, hf, sub_zero]
    rw [hzeroB, mul_zero]
  have hterm_step (n : ℕ) :
      ratInvFact (H := H) (n + 1) *
          LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
          ((pPow e (n + 1)) (mulL f)).coeff (p + ((n + 1 : ℕ) : ℤ)) =
      ratInvFact (H := H) (n + 1) *
          LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
          ((pPow e (n + 1)) f).coeff (p + 1 + ((n + 1 : ℕ) : ℤ)) +
        ratInvFact (H := H) n * LaurentPolynomial.T (-(n : ℤ)) *
          ((pPow e n) h).coeff (p + 1 + (n : ℤ)) := by
    rw [pPow_mulL_succ e n f]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, mulL_coeff]
    simp only [smul_eq_mul]
    have hidx1 : p + ((n + 1 : ℕ) : ℤ) + 1 = p + 1 + ((n + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hidx2 : p + ((n + 1 : ℕ) : ℤ) = p + 1 + (n : ℤ) := by
      push_cast; ring
    rw [hidx1, hidx2]
    have hw := weight_succ_mul (H := H) n
    calc
      ratInvFact (H := H) (n + 1) *
            LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
            (((pPow e (n + 1)) f).coeff
                (p + 1 + ((n + 1 : ℕ) : ℤ)) +
              (((n + 1 : ℕ) : R0) * LaurentPolynomial.T 1) *
                ((pPow e n) h).coeff (p + 1 + (n : ℤ)))
        = ratInvFact (H := H) (n + 1) *
              LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
              ((pPow e (n + 1)) f).coeff
                (p + 1 + ((n + 1 : ℕ) : ℤ)) +
            (ratInvFact (H := H) (n + 1) *
                LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
                (((n + 1 : ℕ) : R0) * LaurentPolynomial.T 1)) *
              ((pPow e n) h).coeff (p + 1 + (n : ℤ)) := by ring
      _ = ratInvFact (H := H) (n + 1) *
              LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
              ((pPow e (n + 1)) f).coeff
                (p + 1 + ((n + 1 : ℕ) : ℤ)) +
            ratInvFact (H := H) n * LaurentPolynomial.T (-(n : ℤ)) *
              ((pPow e n) h).coeff (p + 1 + (n : ℤ)) := by rw [hw]
  have hsplitL :
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) (mulL f)).coeff (p + (m : ℤ))) =
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) f).coeff (p + 1 + (m : ℤ))) +
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) h).coeff (p + 1 + (m : ℤ))) := by
    rw [sum_range_eq_zero_add_shift (fun m =>
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) (mulL f)).coeff (p + (m : ℤ))) B]
    rw [sum_range_eq_zero_add_shift (fun m =>
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) f).coeff (p + 1 + (m : ℤ))) B]
    rw [Finset.sum_range_succ (fun m =>
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) h).coeff (p + 1 + (m : ℤ))) B]
    have hsum :
        (∑ n ∈ Finset.range B,
          ratInvFact (H := H) (n + 1) *
            LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
            ((pPow e (n + 1)) (mulL f)).coeff (p + ((n + 1 : ℕ) : ℤ))) =
        (∑ n ∈ Finset.range B,
          ratInvFact (H := H) (n + 1) *
            LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
            ((pPow e (n + 1)) f).coeff (p + 1 + ((n + 1 : ℕ) : ℤ))) +
        (∑ n ∈ Finset.range B,
          ratInvFact (H := H) n * LaurentPolynomial.T (-(n : ℤ)) *
            ((pPow e n) h).coeff (p + 1 + (n : ℤ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm_step n
    rw [hsum, hterm0, hGB, add_zero]
    ring
  have hsplitR :
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) Ef).coeff (p + 1 + (m : ℤ))) =
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) f).coeff (p + 1 + (m : ℤ))) +
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) h).coeff (p + 1 + (m : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hEf : Ef = f + h := by dsimp [h]; abel
    have hcoef : ((pPow e m) Ef).coeff (p + 1 + (m : ℤ)) =
        ((pPow e m) f).coeff (p + 1 + (m : ℤ)) +
          ((pPow e m) h).coeff (p + 1 + (m : ℤ)) := by
      rw [hEf, map_add, HahnSeries.coeff_add]
    rw [hcoef, mul_add]
  rw [hsplitL, hsplitR]

theorem mulL_divisorR_expY (e : R0) (f : LSer) :
    mulL (divisorR e (expY e f)) = divisorOperator e (divisorR e f) := by
  apply HahnSeries.ext
  funext p
  simp only [mulL_coeff, divisorR_coeff, divisorOperator_coeff]
  let Ef := expY e f
  let B := max (max (coeffBound f (p + 1)) (coeffBound f p))
      (coeffBound Ef (p + 1)) + 1
  have hBf1 : coeffBound f (p + 1) < B := by
    dsimp [B]
    have h1 := le_max_left (coeffBound f (p + 1)) (coeffBound f p)
    have h2 := le_max_left (max (coeffBound f (p + 1)) (coeffBound f p))
      (coeffBound Ef (p + 1))
    omega
  have hBf0 : coeffBound f p < B := by
    dsimp [B]
    have h1 := le_max_right (coeffBound f (p + 1)) (coeffBound f p)
    have h2 := le_max_left (max (coeffBound f (p + 1)) (coeffBound f p))
      (coeffBound Ef (p + 1))
    omega
  have hBE : coeffBound Ef (p + 1) < B := by
    dsimp [B]
    have h1 := le_max_right (max (coeffBound f (p + 1)) (coeffBound f p))
      (coeffBound Ef (p + 1))
    omega
  have hzeroE : ∀ m, B < m →
      ((pPow e m) Ef).coeff (p + 1 + (m : ℤ)) = 0 := by
    intro m hm
    have hmB : max (max (coeffBound f (p + 1)) (coeffBound f p))
        (coeffBound Ef (p + 1)) < m := by dsimp [B] at hm; omega
    have hidx : p + 1 + (m : ℤ) = (p + 1) + (m : ℤ) := by ring
    rw [hidx]
    apply divisorR_term_eq_zero_of_gt_bound e Ef (p + 1)
    have h1 : coeffBound Ef (p + 1) ≤
        max (max (coeffBound f (p + 1)) (coeffBound f p))
          (coeffBound Ef (p + 1)) := le_max_right _ _
    exact lt_of_le_of_lt h1 hmB
  have hzeroF1 : ∀ m, B < m →
      ((pPow e m) f).coeff (p + 1 + (m : ℤ)) = 0 := by
    intro m hm
    have hmB : max (max (coeffBound f (p + 1)) (coeffBound f p))
        (coeffBound Ef (p + 1)) < m := by dsimp [B] at hm; omega
    have hidx : p + 1 + (m : ℤ) = (p + 1) + (m : ℤ) := by ring
    rw [hidx]
    apply divisorR_term_eq_zero_of_gt_bound e f (p + 1)
    have h1 : coeffBound f (p + 1) ≤
        max (coeffBound f (p + 1)) (coeffBound f p) := le_max_left _ _
    have h2 : max (coeffBound f (p + 1)) (coeffBound f p) ≤
        max (max (coeffBound f (p + 1)) (coeffBound f p))
          (coeffBound Ef (p + 1)) := le_max_left _ _
    exact lt_of_le_of_lt (le_trans h1 h2) hmB
  have hzeroF0 : ∀ m, B < m →
      ((pPow e m) f).coeff (p + (m : ℤ)) = 0 := by
    intro m hm
    have hmB : max (max (coeffBound f (p + 1)) (coeffBound f p))
        (coeffBound Ef (p + 1)) < m := by dsimp [B] at hm; omega
    apply divisorR_term_eq_zero_of_gt_bound e f p
    have h1 : coeffBound f p ≤ max (coeffBound f (p + 1)) (coeffBound f p) :=
      le_max_right _ _
    have h2 : max (coeffBound f (p + 1)) (coeffBound f p) ≤
        max (max (coeffBound f (p + 1)) (coeffBound f p))
          (coeffBound Ef (p + 1)) := le_max_left _ _
    exact lt_of_le_of_lt (le_trans h1 h2) hmB
  rw [divisorRCoeff_eq_sum_of_bound e Ef (p + 1) B hzeroE,
      divisorRCoeff_eq_sum_of_bound e f (p + 1) B hzeroF1,
      divisorRCoeff_eq_sum_of_bound e f p B hzeroF0]
  have hLHSsplit :
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) Ef).coeff (p + 1 + (m : ℤ))) =
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e m) f).coeff (p + 1 + (m : ℤ))) +
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((yOp e ((pPow e m) f)).coeff (p + 1 + (m : ℤ)))) +
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e (m + 1)) f).coeff (p + 1 + (m : ℤ))) := by
    have hEdecomp : Ef = f + yOp e f + pLinear e f := by
      dsimp [Ef]
      rw [pLinear_apply]
      abel
    have hsum_eq :
        (∑ m ∈ Finset.range (B + 1),
          ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
            ((pPow e m) Ef).coeff (p + 1 + (m : ℤ))) =
        (∑ m ∈ Finset.range (B + 1),
          ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
            (((pPow e m) f).coeff (p + 1 + (m : ℤ)) +
              ((pPow e m) (yOp e f)).coeff (p + 1 + (m : ℤ)) +
              ((pPow e m) (pLinear e f)).coeff (p + 1 + (m : ℤ)))) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hcoef : ((pPow e m) Ef).coeff (p + 1 + (m : ℤ)) =
          ((pPow e m) f).coeff (p + 1 + (m : ℤ)) +
            ((pPow e m) (yOp e f)).coeff (p + 1 + (m : ℤ)) +
            ((pPow e m) (pLinear e f)).coeff (p + 1 + (m : ℤ)) := by
        have := congrArg (fun x : LSer => (pPow e m) x) hEdecomp
        rw [map_add, map_add] at this
        have hcoef := congrArg (fun x : LSer => x.coeff (p + 1 + (m : ℤ))) this
        simp only [HahnSeries.coeff_add] at hcoef
        exact hcoef
      rw [hcoef]
    rw [hsum_eq]
    have hterm (m : ℕ) :
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
            (((pPow e m) f).coeff (p + 1 + (m : ℤ)) +
              ((pPow e m) (yOp e f)).coeff (p + 1 + (m : ℤ)) +
              ((pPow e m) (pLinear e f)).coeff (p + 1 + (m : ℤ))) =
          ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
              ((pPow e m) f).coeff (p + 1 + (m : ℤ)) +
            ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
              ((yOp e ((pPow e m) f)).coeff (p + 1 + (m : ℤ))) +
            ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
              ((pPow e (m + 1)) f).coeff (p + 1 + (m : ℤ)) := by
      have hy : (pPow e m) (yOp e f) = yOp e ((pPow e m) f) :=
        (yOp_pPow e m f).symm
      have hp : (pPow e m) (pLinear e f) = (pPow e (m + 1)) f := by
        rw [← pLinear_pPow e m f, pPow_apply_succ]
      rw [hy, hp]
      ring
    rw [Finset.sum_congr rfl (fun m _ => hterm m)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hYsum :
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((yOp e ((pPow e m) f)).coeff (p + 1 + (m : ℤ)))) =
      (e - (((p : ℤ)) : R0) * LaurentPolynomial.T 1) *
        (∑ m ∈ Finset.range (B + 1),
          ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
            ((pPow e m) f).coeff (p + (m : ℤ))) -
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          (((m : ℕ) : R0) * LaurentPolynomial.T 1) *
          ((pPow e m) f).coeff (p + (m : ℤ))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [yOp_coeff]
    have hidx : p + 1 + (m : ℤ) - 1 = p + (m : ℤ) := by ring
    rw [hidx]
    have hcast : (((p + (m : ℤ) : ℤ)) : R0) =
        (((p : ℤ)) : R0) + ((m : ℕ) : R0) := by
      push_cast; ring
    rw [hcast]
    ring
  have hPsum :
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          ((pPow e (m + 1)) f).coeff (p + 1 + (m : ℤ))) =
      (∑ m ∈ Finset.range (B + 1),
        ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
          (((m : ℕ) : R0) * LaurentPolynomial.T 1) *
          ((pPow e m) f).coeff (p + (m : ℤ))) := by
    have hlast :
        ratInvFact (H := H) B * LaurentPolynomial.T (-(B : ℤ)) *
          ((pPow e (B + 1)) f).coeff (p + 1 + (B : ℤ)) = 0 := by
      have hzero : ((pPow e (B + 1)) f).coeff (p + 1 + (B : ℤ)) = 0 := by
        have hidx : p + 1 + (B : ℤ) = p + ((B + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hidx]
        exact divisorR_term_eq_zero_of_gt_bound e f p
          (by omega)
      rw [hzero, mul_zero]
    rw [Finset.sum_range_succ (fun m =>
          ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
            ((pPow e (m + 1)) f).coeff (p + 1 + (m : ℤ))) B]
    rw [sum_range_eq_zero_add_shift (fun m =>
          ratInvFact (H := H) m * LaurentPolynomial.T (-(m : ℤ)) *
            (((m : ℕ) : R0) * LaurentPolynomial.T 1) *
            ((pPow e m) f).coeff (p + (m : ℤ))) B]
    have hzero0 :
        ratInvFact (H := H) 0 * LaurentPolynomial.T (-((0 : ℕ) : ℤ)) *
          (((0 : ℕ) : R0) * LaurentPolynomial.T 1) *
          ((pPow e 0) f).coeff (p + ((0 : ℕ) : ℤ)) = 0 := by simp
    rw [hzero0, zero_add, hlast, add_zero]
    apply Finset.sum_congr rfl
    intro n hn
    have hw := weight_succ_mul (H := H) n
    have hidx : p + 1 + ((n : ℕ) : ℤ) = p + ((n + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hidx]
    calc
      ratInvFact (H := H) n * LaurentPolynomial.T (-(n : ℤ)) *
          ((pPow e (n + 1)) f).coeff (p + ((n + 1 : ℕ) : ℤ))
        = ratInvFact (H := H) (n + 1) *
            LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
            (((n + 1 : ℕ) : R0) * LaurentPolynomial.T 1) *
            ((pPow e (n + 1)) f).coeff (p + ((n + 1 : ℕ) : ℤ)) := by
          rw [hw]
      _ = ratInvFact (H := H) (n + 1) *
            LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
            (((n + 1 : ℕ) : R0) * LaurentPolynomial.T 1) *
            ((pPow e (n + 1)) f).coeff (p + (((n + 1 : ℕ) : ℤ))) := rfl
  rw [hLHSsplit, hYsum, hPsum]
  ring

theorem divisorR_mulL_eq_divisorOperator (e : R0) (f : LSer) :
    divisorR e (mulL f) = divisorOperator e (divisorR e f) := by
  rw [divisorR_mulL, mulL_divisorR_expY]

end HodgeAtoms
