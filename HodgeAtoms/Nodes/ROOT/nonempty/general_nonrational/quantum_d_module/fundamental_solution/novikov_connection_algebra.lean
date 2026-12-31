module

public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_bulk_step
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section
namespace HodgeAtoms
open Finset

local notation:max "κ" o:arg a:arg b:arg =>
  bulkKoszulSign (fun j => ite (o j = true) (1 : ℤ) 0)
    (List.get (Multiset.sort (Finsupp.toMultiset a) (· ≤ ·) ++
      Multiset.sort (Finsupp.toMultiset b) (· ≤ ·)))

/-- Reassociate the three factors of a signed degree and bulk convolution. -/
theorem novikov_signed_triple {D J H : Type*} [AddCommMonoid D] [HasAntidiagonal D]
    [LinearOrder J] [AddCommGroup H] (o : J → Bool) (d : D) (m : J →₀ ℕ)
    (F : D → D → D → (J →₀ ℕ) → (J →₀ ℕ) → (J →₀ ℕ) → H) :
    (∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal m,
      κ o v.1 v.2 • ∑ a ∈ antidiagonal u.1, ∑ b ∈ antidiagonal v.1,
        κ o b.1 b.2 • F a.1 a.2 u.2 b.1 b.2 v.2) =
    ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal m,
      κ o v.1 v.2 • ∑ a ∈ antidiagonal u.2, ∑ b ∈ antidiagonal v.2,
        κ o b.1 b.2 • F u.1 a.1 a.2 v.1 b.1 b.2 := by
  simp only [smul_sum]
  have aux (x y z : D) :
      (∑ v ∈ antidiagonal m, ∑ b ∈ antidiagonal v.1,
        κ o v.1 v.2 • κ o b.1 b.2 • F x y z b.1 b.2 v.2) =
      ∑ v ∈ antidiagonal m, ∑ b ∈ antidiagonal v.2,
        κ o v.1 v.2 • κ o b.1 b.2 • F x y z v.1 b.1 b.2 := by
    refine Eq.trans ?_ ((sum_antidiagonal_triple m (fun q r s =>
      κ o q (r + s) • κ o r s • F x y z q r s)).trans ?_)
    · refine sum_congr rfl fun v _ => sum_congr rfl fun b hb => ?_
      rw [← mem_antidiagonal.mp hb, ← mul_smul, ← mul_smul, mul_comm,
        fsKap_mul_assoc, mul_comm]
    · refine sum_congr rfl fun v _ => sum_congr rfl fun b hb => ?_
      rw [mem_antidiagonal.mp hb]
  refine Eq.trans ?_ ((sum_antidiagonal_triple d (fun x y z =>
    ∑ v ∈ antidiagonal m, ∑ b ∈ antidiagonal v.2,
      κ o v.1 v.2 • κ o b.1 b.2 • F x y z v.1 b.1 b.2)).trans ?_)
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => aux a.1 a.2 u.2
  · exact sum_congr rfl fun _ _ => sum_comm

/-- Evaluate the product part of the connection against a shifted coefficient family. -/
theorem novikov_product_evaluation {A H D J I : Type*} [CommRing A]
    [AddCommGroup H] [Module A H] [AddCommMonoid D] [HasAntidiagonal D] [LinearOrder J]
    (o : J → Bool) (S : I → D → (J →₀ ℕ) → (I →₀ A))
    (M : I → D → (J →₀ ℕ) → ℤ → H)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) (i : ℤ) :
    (∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal m, κ o v.1 v.2 •
      Finsupp.linearCombination A (fun t : I × ℕ => M t.1 u.2 v.2 (i - t.2))
        (∑ a ∈ antidiagonal u.1, ∑ b ∈ antidiagonal v.1, κ o b.1 b.2 •
          (p a.1 b.1).sum fun t c =>
            (S t.1 a.2 b.2).sum fun l e => Finsupp.single (l, t.2) (c * e))) =
    ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal m, κ o v.1 v.2 •
      (p u.1 v.1).sum fun t c => c •
        ∑ a ∈ antidiagonal u.2, ∑ b ∈ antidiagonal v.2, κ o b.1 b.2 •
          (S t.1 a.1 b.1).sum fun l e => e • M l a.2 b.2 (i - t.2) := by
  simp only [Finsupp.sum, map_sum, map_zsmul, Finsupp.linearCombination_single, mul_smul]
  refine (novikov_signed_triple o d m (fun x y z q r s =>
    ∑ t ∈ (p x q).support, ∑ l ∈ (S t.1 y r).support,
      p x q t • S t.1 y r l • M l z s (i - t.2))).trans ?_
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => congrArg (κ o v.1 v.2 • ·) ?_
  conv_rhs =>
    arg 2
    ext t
    rw [smul_sum]
  rw [sum_comm (s := (p u.1 v.1).support)]
  refine sum_congr rfl fun a _ => ?_
  simp only [smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun l _ => smul_comm _ _ _

theorem fundamentalSolutionTangentCoefficient_connection
    {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (B : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (basis : I → H) (basisOdd : I → Bool)
    (E : D →+ A) (X : H →ₗ[A] H) (S : I → D → (J →₀ ℕ) → (I →₀ A))
    (hS : ∀ (o : I) (d : D) (m : J →₀ ℕ), (∀ j, bulkOdd j = true → m j ≤ 1) → ∀ r : ℕ,
      E d • genusZeroFundamentalSolution B bulk bulkOdd cor (basis o) (basisOdd o) d m (r + 1) =
        fundamentalSolutionTangentCoefficient B bulk bulkOdd cor basis basisOdd
          (fun d' m' => (S o d' m').mapDomain (fun l => (l, 0))) d m (-(r : ℤ)) -
        X (genusZeroFundamentalSolution B bulk bulkOdd cor (basis o) (basisOdd o) d m r))
    (p q : D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (hq : ∀ d m, (∀ j, bulkOdd j = true → m j ≤ 1) → q d m =
      (p d m).sum (fun t c => Finsupp.single (t.1, t.2 + 1) (E d * c)) +
      ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m,
        bulkKoszulSign (fun j => if bulkOdd j then 1 else 0)
          ((v.1.toMultiset.sort ++ v.2.toMultiset.sort).get) •
          (p u.1 v.1).sum (fun t c =>
            (S t.1 u.2 v.2).sum fun l e => Finsupp.single (l, t.2) (c * e)))
    (d : D) (m : J →₀ ℕ) (i : ℤ) :
    fundamentalSolutionTangentCoefficient B bulk bulkOdd cor basis basisOdd q d m (i + 1) =
      E d • fundamentalSolutionTangentCoefficient B bulk bulkOdd cor basis basisOdd p d m i +
      X (fundamentalSolutionTangentCoefficient B bulk bulkOdd cor basis basisOdd p d m (i + 1)) := by
  classical
  let M (a : I) (x : D) (n : J →₀ ℕ) (e : ℤ) :=
    if e ≤ 0 then genusZeroFundamentalSolution B bulk bulkOdd cor
      (basis a) (basisOdd a) x n (-e).toNat else 0
  have hM (a : I) (x : D) (n : J →₀ ℕ) (hn : ∀ j, bulkOdd j = true → n j ≤ 1)
      (e : ℤ) :
      (∑ u ∈ antidiagonal x, ∑ v ∈ antidiagonal n, κ bulkOdd v.1 v.2 •
        (S a u.1 v.1).sum fun l c => c • M l u.2 v.2 (e + 1)) =
        E x • M a x n e + X (M a x n (e + 1)) := by
    by_cases he : e + 1 ≤ 0
    · let r := (-(e + 1)).toNat
      have hr' : (-e).toNat = r + 1 := by dsimp [r]; omega
      have h := (eq_sub_iff_add_eq.mp (hS a x n hn r)).symm
      rw [fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _ hn] at h
      simp only [fundamentalSolutionPolynomialCoefficient_mapDomain_zero] at h
      simp only [M, he, (show e ≤ 0 by omega), ↓reduceIte, hr']
      exact h
    · simp only [M, he, ↓reduceIte, smul_zero, Finsupp.sum, sum_const_zero, map_zero, add_zero]
      split
      · rw [show (-e).toNat = 0 by omega, genusZeroFundamentalSolution_zero]
        split
        · rename_i h
          rw [h.1, map_zero, zero_smul]
        · rw [smul_zero]
      · rw [smul_zero]
  have hP (P : (I × ℕ) →₀ A) (x : D) (n : J →₀ ℕ) (e : ℤ) :
      fundamentalSolutionPolynomialCoefficient B bulk bulkOdd cor basis basisOdd P x n e =
        Finsupp.linearCombination A (fun t : I × ℕ => M t.1 x n (e - t.2)) P := by
    rw [fundamentalSolutionPolynomialCoefficient.eq_def, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun t _ => ?_
    simp only [M, sub_nonpos, neg_sub]
    split <;> simp
  by_cases hm : ∀ j, bulkOdd j = true → m j ≤ 1
  · have hv (v : (J →₀ ℕ) × (J →₀ ℕ)) (h : v ∈ antidiagonal m) :
        (∀ j, bulkOdd j = true → v.1 j ≤ 1) ∧ (∀ j, bulkOdd j = true → v.2 j ≤ 1) := by
      constructor <;> intro j hj <;> have hle := hm j hj <;>
        rw [← mem_antidiagonal.mp h, Finsupp.add_apply] at hle <;> omega
    simp only [fundamentalSolutionTangentCoefficient_eq_sum B bulk bulkOdd cor basis basisOdd
      _ d m _ hm, hP]
    let Q (x : D) (n : J →₀ ℕ) :=
      (p x n).sum (fun t c => Finsupp.single (t.1, t.2 + 1) (E x * c)) +
      ∑ u ∈ antidiagonal x, ∑ v ∈ antidiagonal n, κ bulkOdd v.1 v.2 •
        (p u.1 v.1).sum (fun t c =>
          (S t.1 u.2 v.2).sum fun l e => Finsupp.single (l, t.2) (c * e))
    have hreplace :
        (∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal m, κ bulkOdd v.1 v.2 •
          Finsupp.linearCombination A (fun t : I × ℕ => M t.1 u.2 v.2 (i + 1 - t.2))
            (q u.1 v.1)) =
        ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal m, κ bulkOdd v.1 v.2 •
          Finsupp.linearCombination A (fun t : I × ℕ => M t.1 u.2 v.2 (i + 1 - t.2))
            (Q u.1 v.1) := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v h => ?_
      rw [show q u.1 v.1 = Q u.1 v.1 from hq _ _ (hv v h).1]
    rw [hreplace]
    simp only [Q, map_add, smul_add, sum_add_distrib]
    rw [novikov_product_evaluation bulkOdd S M p d m (i + 1)]
    conv_rhs => simp only [smul_sum, map_sum, map_zsmul]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v h => ?_
    rw [← smul_add, smul_comm (E d), ← smul_add]
    apply congrArg (κ bulkOdd v.1 v.2 • ·)
    conv_lhs =>
      simp only [Finsupp.sum, map_sum, Finsupp.linearCombination_single, ← sum_add_distrib]
    conv_rhs =>
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_sum, map_sum,
        map_smul, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [Finsupp.sum] at hM
    rw [show i + 1 - (t.2 : ℤ) = i - t.2 + 1 by omega,
      hM t.1 u.2 v.2 (hv v h).2 (i - t.2),
      show i + 1 - ((t.2 + 1 : ℕ) : ℤ) = i - t.2 by omega,
      show E d = E u.1 + E u.2 by rw [← map_add, mem_antidiagonal.mp hu],
      add_smul, mul_smul, smul_add, smul_comm _ (E u.2), add_assoc]
  · simp only [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree
      B bulk bulkOdd cor basis basisOdd _ d m _ hm, smul_zero, map_zero, add_zero]

end HodgeAtoms
