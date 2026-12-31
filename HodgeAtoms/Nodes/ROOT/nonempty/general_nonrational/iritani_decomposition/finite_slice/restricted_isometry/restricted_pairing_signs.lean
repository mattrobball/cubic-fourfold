module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit

/-!
Helpers for the substituted comparison: the sign map acting on the `z`-exponent and the parity
map acting on the odd bulk monomials on a cone-bulk completion. They are multiplicative,
involutive, fix `1`, commute with each other, and are uniquely determined by their coefficient
behaviour.

No Iritani decomposition hypothesis is used here; everything follows from the product formulas
for the coefficients and from separation of the completions by their coefficients.
-/

public noncomputable section

open scoped DirectSum
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Idx[" d "]" => (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- Two `z`-sign maps agree everywhere, hence are equal as linear maps. -/
theorem zNeg_eq_of_coefficient {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ {Z Z' : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data},
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (Z x)) =
          (-1 : ℂ) ^ z * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (Z' x)) =
          (-1 : ℂ) ^ z * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    Z = Z' := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro Z Z' hZ hZ'
  apply LinearMap.ext
  intro x
  apply coneBulk_eq_of_laurentCoefficient laur data (Z x) (Z' x)
  intro β ν z k
  rw [hZ x β ν z k, hZ' x β ν z k]

/-- Two parity maps agree everywhere, hence are equal as linear maps. -/
theorem parity_eq_of_coefficient {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ {P P' : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data},
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (P x)) =
          (-1 : ℂ) ^ ν.2.card * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (P' x)) =
          (-1 : ℂ) ^ ν.2.card * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    P = P' := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro P P' hP hP'
  apply LinearMap.ext
  intro x
  apply coneBulk_eq_of_laurentCoefficient laur data (P x) (P' x)
  intro β ν z k
  rw [hP x β ν z k, hP' x β ν z k]

/-- The `z`-sign map is an involution. -/
theorem zNeg_zNeg {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (Z : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (Z x)) =
          (-1 : ℂ) ^ z * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    ∀ x : coneBulkCompletedAlgebra data, Z (Z x) = x := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro Z hz x
  apply coneBulk_eq_of_laurentCoefficient laur data (Z (Z x)) x
  intro β ν z k
  rw [hz (Z x) β ν z k, hz x β ν z k, ← mul_assoc, ← pow_add]
  have h2 : Even (z + z) := ⟨z, by ring⟩
  rw [h2.neg_one_pow, one_mul]

/-- The parity map is an involution. -/
theorem parity_parity {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (P : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (P x)) =
          (-1 : ℂ) ^ ν.2.card * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    ∀ x : coneBulkCompletedAlgebra data, P (P x) = x := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro P hp x
  apply coneBulk_eq_of_laurentCoefficient laur data (P (P x)) x
  intro β ν z k
  rw [hp (P x) β ν z k, hp x β ν z k, ← mul_assoc, ← pow_add]
  have h2 : Even (ν.2.card + ν.2.card) := ⟨ν.2.card, by ring⟩
  rw [h2.neg_one_pow, one_mul]

/-- The `z`-sign map and the parity map commute. -/
theorem zNeg_parity {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (Z : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data)
      (P : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (Z x)) =
          (-1 : ℂ) ^ z * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (P x)) =
          (-1 : ℂ) ^ ν.2.card * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    ∀ x : coneBulkCompletedAlgebra data, Z (P x) = P (Z x) := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro Z P hz hp x
  apply coneBulk_eq_of_laurentCoefficient laur data (Z (P x)) (P (Z x))
  intro β ν z k
  rw [hz (P x) β ν z k, hp x β ν z k, hp (Z x) β ν z k, hz x β ν z k]
  ring

/-- The `z`-sign map fixes `1`. -/
theorem zNeg_one {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (Z : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (Z x)) =
          (-1 : ℂ) ^ z * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    Z 1 = 1 := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro Z hz
  apply coneBulk_eq_of_laurentCoefficient laur data (Z 1) 1
  intro β ν z k
  rw [hz 1 β ν z k, coneBulkCoefficient_one_eq_ite data β ν]
  by_cases h : β = 0 ∧ ν = (0, ∅)
  · rw [ite_eq_left h, laurentCoefficient_one laur.presentation z k]
    by_cases hk : z = 0 ∧ k = 0
    · rw [ite_eq_left hk, hk.1, pow_zero, one_mul]
    · rw [ite_eq_right hk, mul_zero]
  · rw [ite_eq_right h, map_zero, mul_zero]

/-- The parity map fixes `1`. -/
theorem parity_one {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (P : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (P x)) =
          (-1 : ℂ) ^ ν.2.card * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    P 1 = 1 := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro P hp
  apply coneBulk_eq_of_laurentCoefficient laur data (P 1) 1
  intro β ν z k
  rw [hp 1 β ν z k, coneBulkCoefficient_one_eq_ite data β ν]
  by_cases h : β = 0 ∧ ν = (0, ∅)
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, laurentCoefficient_one laur.presentation z k,
      Finset.card_empty, pow_zero, one_mul]
  · rw [ite_eq_right h, map_zero, mul_zero]

/-- The `z`-sign map is multiplicative. -/
theorem zNeg_mul {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    [Finset.HasAntidiagonal M]
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (Z : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (Z x)) =
          (-1 : ℂ) ^ z * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    ∀ x y : coneBulkCompletedAlgebra data, Z (x * y) = Z x * Z y := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  classical
  intro Z hz x y
  apply coneBulk_eq_of_laurentCoefficient laur data (Z (x * y)) (Z x * Z y)
  intro β ν z k
  have hstep : ∀ (u v : laur.carrier),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        laur.presentation.coefficient q.1 a u *
          laur.presentation.coefficient q.2 (k - a) v).Finite ∧
      laur.presentation.coefficient z k (u * v) =
        ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
          laur.presentation.coefficient q.1 a u *
            laur.presentation.coefficient q.2 (k - a) v :=
    fun u v => laurentCoefficient_mul du laur u v z k
  rw [hz (x * y) β ν z k, coneBulkCoefficient_mul data x y β ν,
    coneBulkCoefficient_mul data (Z x) (Z y) β ν]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun s hs => ?_
  have key : ∀ a : ℤ, (-1 : ℂ) ^ z *
      (∑ q ∈ Finset.antidiagonal z,
        laur.presentation.coefficient q.1 a (coneBulkCoefficient data e.1 (p.1, s) x) *
          laur.presentation.coefficient q.2 (k - a)
            (coneBulkCoefficient data e.2 (p.2, ν.2 \ s) y)) =
      ∑ q ∈ Finset.antidiagonal z,
        laur.presentation.coefficient q.1 a (coneBulkCoefficient data e.1 (p.1, s) (Z x)) *
          laur.presentation.coefficient q.2 (k - a)
            (coneBulkCoefficient data e.2 (p.2, ν.2 \ s) (Z y)) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqz : q.1 + q.2 = z := Finset.mem_antidiagonal.mp hq
    rw [hz x e.1 (p.1, s) q.1 a, hz y e.2 (p.2, ν.2 \ s) q.2 (k - a), ← hqz, pow_add]
    ring
  rw [map_zsmul, map_zsmul, (hstep _ _).2, (hstep _ _).2]
  simp only [zsmul_eq_mul]
  rw [mul_left_comm ((-1 : ℂ) ^ z), mul_finsum, finsum_congr key]

/-- The parity map is multiplicative. -/
theorem parity_mul {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    [Finset.HasAntidiagonal M]
    (data : @ConeBulkCompletionData ℂ inferInstance laur.carrier laur.commRing laur.algebra
      laur.grading M inferInstance degM wt d) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (P : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (P x)) =
          (-1 : ℂ) ^ ν.2.card * laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)) →
    ∀ x y : coneBulkCompletedAlgebra data, P (x * y) = P x * P y := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  classical
  intro P hp x y
  apply coneBulk_eq_of_laurentCoefficient laur data (P (x * y)) (P x * P y)
  intro β ν z k
  have hstep : ∀ (u v : laur.carrier),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        laur.presentation.coefficient q.1 a u *
          laur.presentation.coefficient q.2 (k - a) v).Finite ∧
      laur.presentation.coefficient z k (u * v) =
        ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
          laur.presentation.coefficient q.1 a u *
            laur.presentation.coefficient q.2 (k - a) v :=
    fun u v => laurentCoefficient_mul du laur u v z k
  rw [hp (x * y) β ν z k, coneBulkCoefficient_mul data x y β ν,
    coneBulkCoefficient_mul data (P x) (P y) β ν]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun s hs => ?_
  have hsub : s ⊆ ν.2 := Finset.mem_powerset.mp hs
  have hcard : ν.2.card = s.card + (ν.2 \ s).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hle := Finset.card_le_card hsub
    omega
  have key : ∀ a : ℤ, (-1 : ℂ) ^ ν.2.card *
      (∑ q ∈ Finset.antidiagonal z,
        laur.presentation.coefficient q.1 a (coneBulkCoefficient data e.1 (p.1, s) x) *
          laur.presentation.coefficient q.2 (k - a)
            (coneBulkCoefficient data e.2 (p.2, ν.2 \ s) y)) =
      ∑ q ∈ Finset.antidiagonal z,
        laur.presentation.coefficient q.1 a (coneBulkCoefficient data e.1 (p.1, s) (P x)) *
          laur.presentation.coefficient q.2 (k - a)
            (coneBulkCoefficient data e.2 (p.2, ν.2 \ s) (P y)) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hp x e.1 (p.1, s) q.1 a, hp y e.2 (p.2, ν.2 \ s) q.2 (k - a), hcard, pow_add]
    ring
  rw [map_zsmul, map_zsmul, (hstep _ _).2, (hstep _ _).2]
  simp only [zsmul_eq_mul]
  rw [mul_left_comm ((-1 : ℂ) ^ ν.2.card), mul_finsum, finsum_congr key]

end HodgeAtoms
