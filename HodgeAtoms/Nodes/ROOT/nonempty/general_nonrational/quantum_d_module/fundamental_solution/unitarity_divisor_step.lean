module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

public noncomputable section

open scoped BigOperators Classical

namespace HodgeAtoms

local notation:max "fsUnit" b:arg odd:arg B:arg M:arg N:arg a:arg c:arg d:arg m:arg =>
  ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal m,
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ j *
        (bulkKoszulSign (fun i => ite (odd i = true) (1 : ℤ) 0)
          (List.get (Multiset.sort (Finsupp.toMultiset (Prod.fst q)) (· ≤ ·) ++
            Multiset.sort (Finsupp.toMultiset (Prod.snd q)) (· ≤ ·))) : ℂ) *
        ∑ t, Module.Basis.repr b (M a (Prod.fst p) (Prod.fst q) j) t *
          (-1 : ℂ) ^ ((ite (odd t = true) (1 : ℕ) 0) *
            Multiset.countP (fun i => odd i = true)
              (Finsupp.toMultiset (Prod.snd q))) *
          B (b t) (M c (Prod.snd p) (Prod.snd q) (N - j))

/-- The divisor step of ordinary unitarity: if an even linear combination `x` satisfies the
divisor equation with additive degree functional `E` and symmetric operator `X`, and the
loop-`(N+1)` unitarity sum vanishes at every single-letter bulk monomial in the support of
`x`, then it vanishes at bulk monomial `0` whenever `E d ≠ 0`. -/
theorem fsUnit_divisor_step
    {I D H : Type*} [LinearOrder I] [AddCommMonoid D] [Finset.HasAntidiagonal D]
    [DecidableEq D] [AddCommGroup H] [Module ℂ H] [Fintype I]
    (b : Module.Basis I ℂ H) (odd : I → Bool) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (M : I → D → (I →₀ ℕ) → ℕ → H) (x : I → ℂ) (hx : ∀ i, x i ≠ 0 → odd i = false)
    (E : D →+ ℂ) (X : H →ₗ[ℂ] H) (hX : ∀ u v, B (X u) v = B u (X v))
    (hM0 : ∀ a d m, M a d m 0 = if d = 0 ∧ m = 0 then b a else 0)
    (hdiv : ∀ a d j, ∑ i : I, x i • M a d (Finsupp.single i 1) (j + 1) =
      E d • M a d 0 (j + 1) + X (M a d 0 j))
    (N : ℕ) (a c : I) (d : D) (hd : E d ≠ 0)
    (hstep : ∀ i, x i ≠ 0 → fsUnit b odd B M (N + 1) a c d (Finsupp.single i 1) = 0) :
    fsUnit b odd B M (N + 1) a c d 0 = 0 := by
  classical
  have hpair : ∀ u v : H,
      (∑ t : I, b.repr u t *
          (-1 : ℂ) ^ ((ite (odd t = true) (1 : ℕ) 0) * 0) * B (b t) v) = B u v := by
    intro u v
    simp only [Nat.mul_zero, pow_zero, mul_one]
    conv_rhs => rw [← b.sum_repr u]
    rw [LinearMap.map_sum₂]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hkap_left0 : ∀ q : I →₀ ℕ,
      bulkKoszulSign (fun k => ite (odd k = true) (1 : ℤ) 0)
        (List.get (Multiset.sort (Finsupp.toMultiset (0 : I →₀ ℕ)) (· ≤ ·) ++
          Multiset.sort (Finsupp.toMultiset q) (· ≤ ·))) = 1 := by
    intro q
    apply bulkQDETRRKoszulSorted
    rw [Finsupp.toMultiset_zero, Multiset.sort_zero, List.nil_append]
    exact Multiset.pairwise_sort _ _
  have hkap_right0 : ∀ q : I →₀ ℕ,
      bulkKoszulSign (fun k => ite (odd k = true) (1 : ℤ) 0)
        (List.get (Multiset.sort (Finsupp.toMultiset q) (· ≤ ·) ++
          Multiset.sort (Finsupp.toMultiset (0 : I →₀ ℕ)) (· ≤ ·))) = 1 := by
    intro q
    apply bulkQDETRRKoszulSorted
    rw [Finsupp.toMultiset_zero, Multiset.sort_zero, List.append_nil]
    exact Multiset.pairwise_sort _ _
  have hcnt_single : ∀ i : I, odd i = false →
      Multiset.countP (fun k => odd k = true)
        (Finsupp.toMultiset (Finsupp.single i 1)) = 0 := by
    intro i hi
    rw [Finsupp.toMultiset_single, Multiset.nsmul_singleton,
      ← Multiset.coe_replicate, Multiset.coe_countP, List.countP_replicate]
    simp [hi]
  have hanti_single : ∀ (i : I) (F : (I →₀ ℕ) × (I →₀ ℕ) → ℂ),
      (∑ q ∈ Finset.antidiagonal (Finsupp.single i 1), F q) =
        F (0, Finsupp.single i 1) + F (Finsupp.single i 1, 0) := by
    intro i F
    have h1 : (Finset.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide
    rw [Finsupp.antidiagonal_single, h1, Finset.sum_map]
    rw [Finset.sum_pair (by decide : ((0 : ℕ), (1 : ℕ)) ≠ (1, 0))]
    simp
  have hzero_fsUnit : fsUnit b odd B M (N + 1) a c d 0 =
      ∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
        (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j)) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Finsupp.antidiagonal_zero, Finset.sum_singleton]
    apply Finset.sum_congr rfl
    intro j _
    rw [hkap_left0 0, Finsupp.toMultiset_zero, Multiset.countP_zero, hpair]
    simp
  have hsingle_term : ∀ i : I,
      x i * fsUnit b odd B M (N + 1) a c d (Finsupp.single i 1) =
        (∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
          (-1 : ℂ) ^ j *
            B (M a p.1 0 j) (x i • M c p.2 (Finsupp.single i 1) ((N + 1) - j))) +
        (∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
          (-1 : ℂ) ^ j *
            B (x i • M a p.1 (Finsupp.single i 1) j) (M c p.2 0 ((N + 1) - j))) := by
    intro i
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hi : odd i = false := hx i hxi
      have hexp : fsUnit b odd B M (N + 1) a c d (Finsupp.single i 1) =
          (∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
            (-1 : ℂ) ^ j *
              B (M a p.1 0 j) (M c p.2 (Finsupp.single i 1) ((N + 1) - j))) +
          (∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
            (-1 : ℂ) ^ j *
              B (M a p.1 (Finsupp.single i 1) j) (M c p.2 0 ((N + 1) - j))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [hanti_single i]
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          rw [hkap_left0 (Finsupp.single i 1), hcnt_single i hi, hpair]
          simp
        · apply Finset.sum_congr rfl
          intro j _
          rw [hkap_right0 (Finsupp.single i 1), Finsupp.toMultiset_zero, Multiset.countP_zero, hpair]
          simp
      rw [hexp, mul_add]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, smul_eq_mul]
        ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
  have hsum_zero : (∑ i : I, x i * fsUnit b odd B M (N + 1) a c d (Finsupp.single i 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hxi : x i = 0
    · simp [hxi]
    · rw [hstep i hxi, mul_zero]
  have hsum_split :
      (∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
        (-1 : ℂ) ^ j *
          B (M a p.1 0 j) (∑ i : I, x i • M c p.2 (Finsupp.single i 1) ((N + 1) - j))) +
      (∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
        (-1 : ℂ) ^ j *
          B (∑ i : I, x i • M a p.1 (Finsupp.single i 1) j) (M c p.2 0 ((N + 1) - j))) = 0 := by
    calc _ = (∑ i : I, ∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
              (-1 : ℂ) ^ j *
                B (M a p.1 0 j) (x i • M c p.2 (Finsupp.single i 1) ((N + 1) - j))) +
            (∑ i : I, ∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
              (-1 : ℂ) ^ j *
                B (x i • M a p.1 (Finsupp.single i 1) j) (M c p.2 0 ((N + 1) - j))) := by
            congr 1
            · conv_rhs => rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro p _
              conv_rhs => rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [map_sum, Finset.mul_sum]
            · conv_rhs => rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro p _
              conv_rhs => rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [LinearMap.map_sum₂, Finset.mul_sum]
      _ = ∑ i : I, x i * fsUnit b odd B M (N + 1) a c d (Finsupp.single i 1) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => (hsingle_term i).symm)
      _ = 0 := hsum_zero
  have hEM0 : ∀ (u : I) (p' : D), E p' • M u p' 0 0 = 0 := by
    intro u p'
    by_cases hp' : p' = 0
    · subst hp'
      simp
    · rw [hM0, ite_eq_right (by simp [hp']), smul_zero]
  have hM_single0 : ∀ (u : I) (p' : D) (i : I), M u p' (Finsupp.single i 1) 0 = 0 := by
    intro u p' i
    rw [hM0, ite_eq_right]
    rintro ⟨-, h0⟩
    have := congrArg (fun f : I →₀ ℕ => f i) h0
    simp at this
  have hfirst : ∀ p : D × D,
      (∑ j ∈ Finset.range (N + 2),
        (-1 : ℂ) ^ j *
          B (M a p.1 0 j) (∑ i : I, x i • M c p.2 (Finsupp.single i 1) ((N + 1) - j))) =
        E p.2 * (∑ j ∈ Finset.range (N + 2),
          (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j))) +
        (∑ j ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ j * B (M a p.1 0 j) (X (M c p.2 0 (N - j)))) := by
    intro p
    rw [Finset.sum_range_succ (n := N + 1)]
    have hlast_lhs :
        (-1 : ℂ) ^ (N + 1) *
          B (M a p.1 0 (N + 1)) (∑ i : I, x i • M c p.2 (Finsupp.single i 1) ((N + 1) - (N + 1))) = 0 := by
      simp [hM_single0]
    rw [hlast_lhs, add_zero]
    have hlast_rhs :
        E p.2 * ((-1 : ℂ) ^ (N + 1) * B (M a p.1 0 (N + 1)) (M c p.2 0 ((N + 1) - (N + 1)))) = 0 := by
      rw [Nat.sub_self]
      have h0 : E p.2 * B (M a p.1 0 (N + 1)) (M c p.2 0 0) = 0 := by
        calc E p.2 * B (M a p.1 0 (N + 1)) (M c p.2 0 0)
            = B (M a p.1 0 (N + 1)) (E p.2 • M c p.2 0 0) := by rw [map_smul, smul_eq_mul]
          _ = 0 := by rw [hEM0 c p.2, map_zero]
      calc E p.2 * ((-1 : ℂ) ^ (N + 1) * B (M a p.1 0 (N + 1)) (M c p.2 0 0))
          = (-1 : ℂ) ^ (N + 1) * (E p.2 * B (M a p.1 0 (N + 1)) (M c p.2 0 0)) := by ring
        _ = 0 := by rw [h0, mul_zero]
    rw [Finset.sum_range_succ (n := N + 1), mul_add, hlast_rhs, add_zero,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < N + 1 := Finset.mem_range.mp hj
    have hsub : (N + 1) - j = (N - j) + 1 := by omega
    rw [hsub, hdiv c p.2 (N - j), map_add, map_smul, smul_eq_mul]
    ring
  have hsecond : ∀ p : D × D,
      (∑ j ∈ Finset.range (N + 2),
        (-1 : ℂ) ^ j *
          B (∑ i : I, x i • M a p.1 (Finsupp.single i 1) j) (M c p.2 0 ((N + 1) - j))) =
        E p.1 * (∑ j ∈ Finset.range (N + 2),
          (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j))) +
        (∑ j ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ (j + 1) * B (X (M a p.1 0 j)) (M c p.2 0 (N - j))) := by
    intro p
    rw [Finset.sum_range_succ' (n := N + 1)]
    have hzero_lhs :
        (-1 : ℂ) ^ 0 *
          B (∑ i : I, x i • M a p.1 (Finsupp.single i 1) 0) (M c p.2 0 ((N + 1) - 0)) = 0 := by
      simp [hM_single0]
    rw [hzero_lhs, add_zero]
    have hzero_rhs :
        E p.1 * ((-1 : ℂ) ^ 0 * B (M a p.1 0 0) (M c p.2 0 ((N + 1) - 0))) = 0 := by
      have h0 : E p.1 * B (M a p.1 0 0) (M c p.2 0 (N + 1)) = 0 := by
        calc E p.1 * B (M a p.1 0 0) (M c p.2 0 (N + 1))
            = B (E p.1 • M a p.1 0 0) (M c p.2 0 (N + 1)) := by
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          _ = 0 := by rw [hEM0 a p.1, map_zero, LinearMap.zero_apply]
      simpa using h0
    rw [Finset.sum_range_succ' (n := N + 1), mul_add, hzero_rhs, add_zero,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : (N + 1) - (j + 1) = N - j := Nat.succ_sub_succ N j
    rw [hsub, hdiv a p.1 j, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  have hcombine :
      E d * fsUnit b odd B M (N + 1) a c d 0 = 0 := by
    rw [hzero_fsUnit, Finset.mul_sum]
    calc (∑ p ∈ Finset.antidiagonal d,
            E d * ∑ j ∈ Finset.range (N + 2),
              (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j)))
        = ∑ p ∈ Finset.antidiagonal d,
            ((E p.2 * (∑ j ∈ Finset.range (N + 2),
                (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j))) +
              (∑ j ∈ Finset.range (N + 1),
                (-1 : ℂ) ^ j * B (M a p.1 0 j) (X (M c p.2 0 (N - j))))) +
            (E p.1 * (∑ j ∈ Finset.range (N + 2),
                (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j))) +
              (∑ j ∈ Finset.range (N + 1),
                (-1 : ℂ) ^ (j + 1) * B (X (M a p.1 0 j)) (M c p.2 0 (N - j))))) := by
          apply Finset.sum_congr rfl
          intro p hp
          have hE : E p.2 + E p.1 = E d := by
            rw [add_comm, ← E.map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
          have hcancel :
              (∑ j ∈ Finset.range (N + 1),
                (-1 : ℂ) ^ j * B (M a p.1 0 j) (X (M c p.2 0 (N - j)))) +
              (∑ j ∈ Finset.range (N + 1),
                (-1 : ℂ) ^ (j + 1) * B (X (M a p.1 0 j)) (M c p.2 0 (N - j))) = 0 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_eq_zero
            intro j _
            rw [hX, pow_succ]
            ring
          rw [← hE]
          have hadd : (E p.2 + E p.1) * ∑ j ∈ Finset.range (N + 2),
              (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j)) =
            (E p.2 * (∑ j ∈ Finset.range (N + 2),
                (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j))) +
              (∑ j ∈ Finset.range (N + 1),
                (-1 : ℂ) ^ j * B (M a p.1 0 j) (X (M c p.2 0 (N - j))))) +
            (E p.1 * (∑ j ∈ Finset.range (N + 2),
                (-1 : ℂ) ^ j * B (M a p.1 0 j) (M c p.2 0 ((N + 1) - j))) +
              (∑ j ∈ Finset.range (N + 1),
                (-1 : ℂ) ^ (j + 1) * B (X (M a p.1 0 j)) (M c p.2 0 (N - j)))) -
            ((∑ j ∈ Finset.range (N + 1),
                (-1 : ℂ) ^ j * B (M a p.1 0 j) (X (M c p.2 0 (N - j)))) +
              (∑ j ∈ Finset.range (N + 1),
                (-1 : ℂ) ^ (j + 1) * B (X (M a p.1 0 j)) (M c p.2 0 (N - j)))) := by ring
          rw [hadd, hcancel, sub_zero]
      _ = (∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
            (-1 : ℂ) ^ j *
              B (M a p.1 0 j) (∑ i : I, x i • M c p.2 (Finsupp.single i 1) ((N + 1) - j))) +
          (∑ p ∈ Finset.antidiagonal d, ∑ j ∈ Finset.range (N + 2),
            (-1 : ℂ) ^ j *
              B (∑ i : I, x i • M a p.1 (Finsupp.single i 1) j) (M c p.2 0 ((N + 1) - j))) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl (fun p _ => (hfirst p).symm)
          · exact Finset.sum_congr rfl (fun p _ => (hsecond p).symm)
      _ = 0 := hsum_split
  exact (mul_eq_zero.mp hcombine).resolve_left hd

end HodgeAtoms
