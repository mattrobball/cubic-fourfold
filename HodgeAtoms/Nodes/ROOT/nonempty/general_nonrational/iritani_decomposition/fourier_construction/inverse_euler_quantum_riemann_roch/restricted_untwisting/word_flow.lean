module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_sum
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

section Uniqueness

/-- The polynomials whose coefficients of index at most `n` vanish absorb products. -/
theorem coeff_mul_eq_zero_of_left {S : Type*} [Ring S] {n : ℕ} {p : Polynomial S}
    (hp : ∀ i ≤ n, p.coeff i = 0) (q : Polynomial S) : ∀ i ≤ n, (p * q).coeff i = 0 :=
  fun i hi => by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hp x.1 (by omega), zero_mul]

theorem coeff_mul_eq_zero_of_right {S : Type*} [Ring S] {n : ℕ} (p : Polynomial S)
    {q : Polynomial S} (hq : ∀ i ≤ n, q.coeff i = 0) : ∀ i ≤ n, (p * q).coeff i = 0 :=
  fun i hi => by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hq x.2 (by omega), mul_zero]

/-- A family of polynomials with zero constant terms is zero if its derivative vanishes to every
order to which the family vanishes. -/
theorem eq_zero_of_derivative_vanishing {S : Type*} [Ring S] [Algebra ℂ S] {O : Type*}
    (E G : O → Polynomial S) (h0 : ∀ o, (E o).coeff 0 = 0)
    (hE : ∀ o, Polynomial.derivative (E o) = G o)
    (hG : ∀ n, (∀ o, ∀ i ≤ n, (E o).coeff i = 0) → ∀ o, (G o).coeff n = 0) : ∀ o, E o = 0 := by
  have key : ∀ n o, ∀ i ≤ n, (E o).coeff i = 0 := by
    intro n
    induction n with
    | zero =>
      intro o i hi
      rw [Nat.le_zero.mp hi]
      exact h0 o
    | succ n ih =>
      intro o i hi
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact ih o i (by omega)
      · have hin : i = n + 1 := le_antisymm hi h
        subst hin
        have h1 := hG n ih o
        rw [← hE, Polynomial.coeff_derivative] at h1
        have h2 : ((n : ℂ) + 1) • (E o).coeff (n + 1) = 0 := by
          rw [← h1, Algebra.smul_def, map_add, map_natCast, map_one]
          exact (((Nat.cast_commute n _).add_left (Commute.one_left _))).eq
        have h3 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
        rw [← one_smul ℂ ((E o).coeff (n + 1)), ← inv_mul_cancel₀ h3, mul_smul, h2, smul_zero]
  intro o
  ext i
  exact key i o i le_rfl

end Uniqueness

section Flow

variable {S : Type*} [Ring S] [Algebra ℂ S] {Λ : Type*} [Fintype Λ] (dg : Λ → ℤ)

theorem wordSumInsert_sum_smul (m : ℕ) (f : (Fin (m + 1) → Λ) → S) (t : Λ → S) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (x : ι → Λ → S) :
    wordSumInsert dg m f t (fun l => ∑ i ∈ s, c i • x i l) =
      ∑ i ∈ s, c i • wordSumInsert dg m f t (x i) := by
  simp only [wordSumInsert_eq, Finset.sum_mul, Finset.smul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_mul_assoc]
  rw [smul_comm]

/-- The exponential series of word sums, up to length `K`. -/
noncomputable def wordSeries (K : ℕ) (f : ∀ m, (Fin m → Λ) → S) (t : Λ → S) : S :=
  ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • wordSum dg m (f m) t

theorem wordSeries_def (K : ℕ) (f : ∀ m, (Fin m → Λ) → S) (t : Λ → S) :
    wordSeries dg K f t =
      ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • wordSum dg m (f m) t := by rfl

/-- The derivative of the exponential series of word sums in the direction `v`. -/
noncomputable def wordSeriesInsert (K : ℕ) (f : ∀ m, (Fin m → Λ) → S) (t v : Λ → S) : S :=
  ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • wordSumInsert dg m (f (m + 1)) t v

theorem wordSeriesInsert_def (K : ℕ) (f : ∀ m, (Fin m → Λ) → S) (t v : Λ → S) :
    wordSeriesInsert dg K f t v =
      ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • wordSumInsert dg m (f (m + 1)) t v := by
  rfl

theorem wordSeriesInsert_add (K : ℕ) (f : ∀ m, (Fin m → Λ) → S) (t v v' : Λ → S) :
    wordSeriesInsert dg K f t (v + v') =
      wordSeriesInsert dg K f t v + wordSeriesInsert dg K f t v' := by
  simp only [wordSeriesInsert_def, wordSumInsert_add, smul_add, Finset.sum_add_distrib]

theorem wordSeriesInsert_neg (K : ℕ) (f : ∀ m, (Fin m → Λ) → S) (t v : Λ → S) :
    wordSeriesInsert dg K f t (-v) = -wordSeriesInsert dg K f t v := by
  simp only [wordSeriesInsert_def, wordSumInsert_neg, smul_neg, Finset.sum_neg_distrib]

variable {dg}

/-- The insertion depends only on the values at the letters that the structure constants see. -/
theorem wordSeriesInsert_congr (K : ℕ) (f : ∀ m, (Fin m → Λ) → S) (t v v' : Λ → S)
    (h : ∀ l, v l = v' l ∨ ∀ m w, f (m + 1) (Fin.cons l w) = 0) :
    wordSeriesInsert dg K f t v = wordSeriesInsert dg K f t v' := by
  simp only [wordSeriesInsert_def, wordSumInsert_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine congrArg _ (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ => ?_)
  rcases h l with h | h
  · rw [h]
  · rw [h, mul_zero, mul_zero]

/-- The insertion of a vector with values in a right ideal lies in the ideal. -/
theorem wordSeriesInsert_mem (Z : Submodule ℂ S) (hZ : ∀ x ∈ Z, ∀ y, x * y ∈ Z) (K : ℕ)
    (f : ∀ m, (Fin m → Λ) → S) (t v : Λ → S) (hv : ∀ l, v l ∈ Z) :
    wordSeriesInsert dg K f t v ∈ Z := by
  simp only [wordSeriesInsert_def, wordSumInsert_eq]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ =>
    Submodule.sum_mem _ fun w _ => hZ _ (zsmul_mem (hZ _ (hv l) _) _) _)

/-- Central multiples and sums of structure constants pass through the series. -/
theorem wordSeries_sum_mul (K : ℕ) {ι : Type*} (s : Finset ι) (c : ι → S)
    (hc : ∀ i x, c i * x = x * c i) (f : ι → ∀ m, (Fin m → Λ) → S) (t : Λ → S) :
    wordSeries dg K (fun m w => ∑ i ∈ s, c i * f i m w) t =
      ∑ i ∈ s, c i * wordSeries dg K (f i) t := by
  simp only [wordSeries_def, wordSum_def, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  rw [mul_smul_comm, ← mul_assoc, ← hc, mul_assoc]

omit [Algebra ℂ S] in
/-- If all products of at least `K` values of `t` vanish, an insertion into `K` of them vanishes. -/
theorem wordSumInsert_eq_zero (K : ℕ) (t : Λ → S)
    (hnil : ∀ l : List Λ, K ≤ l.length → (l.map t).prod = 0) (m : ℕ) (hm : K ≤ m)
    (f : (Fin (m + 1) → Λ) → S) (v : Λ → S) : wordSumInsert dg m f t v = 0 := by
  rw [wordSumInsert_eq]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun w _ => ?_
  have h := hnil (List.ofFn w) (by simpa using hm)
  rw [List.map_ofFn] at h
  rw [wordProd_def, h]
  simp

omit [Algebra ℂ S] in
/-- The same when the inserted vector is itself a word sum in `t`. -/
theorem wordSumInsert_wordSum_eq_zero (K : ℕ) (t : Λ → S)
    (hnil : ∀ l : List Λ, K ≤ l.length → (l.map t).prod = 0) (i j : ℕ) (hm : K ≤ i + j)
    (f : (Fin (j + 1) → Λ) → S) (A : (Fin i → Λ) → Λ → S) (hA : ∀ w l s, A w l * s = s * A w l) :
    wordSumInsert dg j f t (fun l => wordSum dg i (fun w => A w l) t) = 0 := by
  rw [wordSumInsert_eq]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun w _ => ?_
  have h0 : wordSum dg i (fun w => A w l) t * wordProd (dg ∘ w) (t ∘ w) = 0 := by
    rw [wordSum_def, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    have h := hnil (List.ofFn u ++ List.ofFn w) (by simpa using hm)
    rw [List.map_append, List.prod_append, List.map_ofFn, List.map_ofFn] at h
    rw [mul_assoc, hA, ← mul_assoc, wordProd_def, wordProd_def, smul_mul_smul_comm, h]
    simp
  rw [h0]
  simp

variable {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P)

include hP in
/-- The differential equation of the series of word sums whose structure constants satisfy the
quadratic flow identity: `D` of the series is the derivative of the series in the direction
`D t - v₀ + M t - (series contracted with N)`, plus a linear term and a term from words of length
one. -/
theorem derivation_wordSeries {O ι : Type*} (D : S →ₗ[ℂ] S) (K : ℕ)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (C : ∀ m, (Fin m → Λ) → O → S) (hsym : ∀ m o, IsSuperSymmetric dg fun w => C m w o)
    (v₀ : Λ → S) (M : Λ → Λ → S) (hM : ∀ a b s, M a b * s = s * M a b)
    (hv₀ : ∀ a s, v₀ a * s = s * v₀ a) (hv₀p : ∀ a, v₀ a ≠ 0 → ¬ Odd (dg a))
    (hMp : ∀ a b, M a b ≠ 0 → (Odd (dg a) ↔ Odd (dg b)))
    (A : ∀ i, (Fin i → Λ) → Λ → S) (hA : ∀ i w l s, A i w l * s = s * A i w l)
    (hAp : ∀ i w l, A i w l ≠ 0 → (Odd (oddCount (dg ∘ w)) ↔ Odd (dg l)))
    (R : ι → O → S) (sR : O → Finset ι) (ρ : ι → O → O) (hR : ∀ a b s, R a b * s = s * R a b)
    (U : Λ → O → S)
    (hflow : ∀ m, m ≤ K → ∀ w o, D (C m w o) =
      -(∑ l, v₀ l * C (m + 1) (Fin.cons l w) o) +
      (∑ r, ∑ a, M a (w r) * C m (Function.update w r a) o) +
      (∑ o' ∈ sR o, R o' o * C m w (ρ o' o)) -
      (∑ I : Finset (Fin m), ((-1 : ℤ) ^ inversionCount (dg ∘ w) I Iᶜ) • ∑ l,
          A I.card (fun i => w (I.orderEmbOfFin rfl i)) l *
            C (Iᶜ.card + 1) (Fin.cons l fun i => w (Iᶜ.orderEmbOfFin rfl i)) o) +
      ∑ r : Fin m, if m = 1 then U (w r) o else 0)
    (t : Λ → S) (ht : ∀ l, t l ∈ P (dg l)) (hDt : ∀ l, D (t l) ∈ P (dg l))
    (hMt : ∀ a, ∑ b, M a b * t b ∈ P (dg a)) (hK : 1 ≤ K)
    (hnil : ∀ l : List Λ, K ≤ l.length → (l.map t).prod = 0) (o : O) :
    D (wordSeries dg K (fun m w => C m w o) t) =
      wordSeriesInsert dg K (fun m w => C m w o) t
          ((fun l => D (t l)) + -v₀ + (fun a => ∑ b, M a b * t b) +
            -(fun l => wordSeries dg K (fun m w => A m w l) t)) +
        (∑ o' ∈ sR o, R o' o * wordSeries dg K (fun m w => C m w (ρ o' o)) t) + ∑ l, t l * U l o := by
  classical
  -- the insertions with a vector `v` coming from the slots of a word of length `m`
  have slot : ∀ x : ℕ → S, x K = 0 →
      ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • (m • x (m - 1)) =
        ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • x m := by
    intro x hx
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun m => ((m.factorial : ℂ)⁻¹) • x m), hx]
    simp only [zero_smul, smul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  -- the seven pieces of `D` of a word sum of length `m`
  have piece : ∀ m, m ≤ K → D (wordSum dg m (fun w => C m w o) t) =
      m • wordSumInsert dg (m - 1) (fun w => C (m - 1 + 1) w o) t (fun l => D (t l)) -
      wordSumInsert dg m (fun w => C (m + 1) w o) t v₀ +
      m • wordSumInsert dg (m - 1) (fun w => C (m - 1 + 1) w o) t (fun a => ∑ b, M a b * t b) +
      (∑ o' ∈ sR o, R o' o * wordSum dg m (fun w => C m w (ρ o' o)) t) -
      (∑ i ∈ Finset.range (m + 1), m.choose i • wordSumInsert dg (m - i)
          (fun w => C (m - i + 1) w o) t (fun l => wordSum dg i (fun w => A i w l) t)) +
      if m = 1 then ∑ l, t l * U l o else 0 := by
    intro m hmK
    have hDD : D (wordSum dg m (fun w => C m w o) t) = wordSum dg m (fun w => D (C m w o)) t +
        m • wordSumInsert dg (m - 1) (fun w => C (m - 1 + 1) w o) t (fun l => D (t l)) := by
      cases m with
      | zero =>
        have h := derivation_wordSum_zero (dg := dg) D.toAddMonoidHom (fun w => C 0 w o) t
        simpa using h
      | succ m =>
        exact derivation_wordSum_succ hP D.toAddMonoidHom hD (fun w => C (m + 1) w o)
          (hsym (m + 1) o) t ht hDt
    have h1 : wordSum dg m (fun w => ∑ l, v₀ l * C (m + 1) (Fin.cons l w) o) t =
        wordSumInsert dg m (fun w => C (m + 1) w o) t v₀ := by
      rw [wordSum_def, wordSumInsert_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h0 : v₀ l = 0
      · simp [h0]
      · rw [ite_eq_right (hv₀p l h0), one_smul, ← mul_assoc, ← hv₀]
    have h2 : wordSum dg m (fun w => ∑ r, ∑ a, M a (w r) * C m (Function.update w r a) o) t =
        m • wordSumInsert dg (m - 1) (fun w => C (m - 1 + 1) w o) t
          (fun a => ∑ b, M a b * t b) := by
      cases m with
      | zero => simp [wordSum_def]
      | succ m =>
        have h := fun r => sum_slot_matrix hP (fun w => C (m + 1) w o) (hsym (m + 1) o) t ht M hM
          hMp hMt r
        rw [wordSum_def]
        simp only [Finset.mul_sum (s := (Finset.univ : Finset (Fin (m + 1))))]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ => h r]
        simp
    have h3 : wordSum dg m (fun w => ∑ o' ∈ sR o, R o' o * C m w (ρ o' o)) t =
        ∑ o' ∈ sR o, R o' o * wordSum dg m (fun w => C m w (ρ o' o)) t := by
      simp only [wordSum_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun w _ => ?_
      rw [← mul_assoc, ← hR, mul_assoc]
    have h4 := sum_split hP A hA hAp (fun j w => C (j + 1) w o) t ht m
    have h5 : wordSum dg m (fun w => ∑ r : Fin m, if m = 1 then U (w r) o else 0) t =
        if m = 1 then ∑ l, t l * U l o else 0 := by
      split_ifs with h
      · subst h
        rw [wordSum_def, ← (Equiv.funUnique (Fin 1) Λ).symm.sum_comp]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hc : ∀ w : Fin 1 → Λ, wordProd (dg ∘ w) (t ∘ w) = t (w 0) := fun w => by
          have h0 : (oddCount (dg ∘ w)).choose 2 = 0 := by
            rw [oddCount_def, Fin.sum_univ_one]
            split_ifs <;> decide
          rw [wordProd_def, h0]
          simp
        rw [hc]
        simp
      · simp [wordSum_def]
    rw [hDD]
    simp only [hflow m hmK]
    rw [← h1, ← h2, ← h3, ← h4, ← h5]
    simp only [wordSum_def, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    abel
  have node : ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        ∑ i ∈ Finset.range (m + 1), m.choose i • wordSumInsert dg (m - i)
          (fun w => C (m - i + 1) w o) t (fun l => wordSum dg i (fun w => A i w l) t) =
      wordSeriesInsert dg K (fun m w => C m w o) t
        (fun l => wordSeries dg K (fun m w => A m w l) t) := by
    let G : ℕ → ℕ → S := fun i j => ((i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) •
      wordSumInsert dg j (fun w => C (j + 1) w o) t (fun l => wordSum dg i (fun w => A i w l) t)
    have hG : ∀ i j, K ≤ i + j → G i j = 0 := fun i j hij => by
      simp only [G]
      rw [wordSumInsert_wordSum_eq_zero K t hnil i j hij _ (A i) (hA i), smul_zero]
    have hl : ∀ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        ∑ i ∈ Finset.range (m + 1), m.choose i • wordSumInsert dg (m - i)
          (fun w => C (m - i + 1) w o) t (fun l => wordSum dg i (fun w => A i w l) t) =
        ∑ i ∈ Finset.range (m + 1), G i (m - i) := fun m _ => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [G]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      rw [Nat.cast_choose ℂ him]
      have := Nat.cast_ne_zero (R := ℂ).mpr (Nat.factorial_ne_zero m)
      field_simp
    rw [Finset.sum_congr rfl hl, Finset.sum_range_diag_flip (K + 1) G]
    have hr : ∀ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1 - i), G i j =
        ∑ j ∈ Finset.range (K + 1), G i j := fun i _ =>
      Finset.sum_subset (Finset.range_subset_range.mpr (Nat.sub_le _ _)) fun j _ hj =>
        hG i j (by rw [Finset.mem_range] at hj; omega)
    rw [Finset.sum_congr rfl hr, Finset.sum_comm, wordSeriesInsert_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [wordSeries_def]
    rw [wordSumInsert_sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G]
    rw [smul_smul, mul_comm]
  have hzero : ∀ v, wordSumInsert dg K (fun w => C (K + 1) w o) t v = 0 := fun v =>
    wordSumInsert_eq_zero K t hnil K le_rfl _ v
  have hU : ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
      (if m = 1 then ∑ l, t l * U l o else 0) = ∑ l, t l * U l o := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [wordSeriesInsert_add, wordSeriesInsert_add, wordSeriesInsert_add, wordSeriesInsert_neg,
    wordSeriesInsert_neg, ← node]
  rw [wordSeries_def, map_sum]
  simp only [map_smul]
  rw [Finset.sum_congr rfl fun m hm => congrArg (((m.factorial : ℂ)⁻¹) • ·)
    (piece m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [slot (fun m => wordSumInsert dg m (fun w => C (m + 1) w o) t fun l => D (t l)) (hzero _),
    slot (fun m => wordSumInsert dg m (fun w => C (m + 1) w o) t fun a => ∑ b, M a b * t b)
      (hzero _), hU]
  have hRsum : ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
      ∑ o' ∈ sR o, R o' o * wordSum dg m (fun w => C m w (ρ o' o)) t =
      ∑ o' ∈ sR o, R o' o * wordSeries dg K (fun m w => C m w (ρ o' o)) t := by
    simp only [wordSeries_def, Finset.smul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_smul_comm]
  rw [hRsum]
  simp only [wordSeriesInsert_def]
  abel

end Flow

end HodgeAtoms.QRR
