module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.Antidiag.Prod
public import TauCeti.Data.Finsupp.Antidiagonal
public import TauCeti.Data.Finsupp.Multiset
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public noncomputable section

open scoped BigOperators Classical

namespace HodgeAtoms

local notation:max "fsKap" odd:arg q:arg r:arg =>
  bulkKoszulSign (fun i => ite (odd i = true) (1 : ℤ) 0)
    (List.get (Multiset.sort (Finsupp.toMultiset q) (· ≤ ·) ++
      Multiset.sort (Finsupp.toMultiset r) (· ≤ ·)))

local notation:max "fsPar" o:arg => ite (o = true) (1 : ℕ) 0

local notation:max "fsCnt" odd:arg q:arg =>
  Multiset.countP (fun i => odd i = true) (Finsupp.toMultiset q)

local notation:max "fsExp" odd:arg q:arg r:arg =>
  Finsupp.sum q fun j nj => nj * (Finsupp.sum r fun k nk =>
    ite (odd j = true ∧ odd k = true ∧ k < j) nk 0)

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

/-- The odd count is additive in the monomial. -/
theorem fsCnt_add {I : Type*} [LinearOrder I] (odd : I → Bool) (q r : I →₀ ℕ) :
    fsCnt odd (q + r) = fsCnt odd q + fsCnt odd r := by
  change Multiset.countP (fun i => odd i = true) (Finsupp.toMultiset (q + r)) =
    Multiset.countP (fun i => odd i = true) (Finsupp.toMultiset q) +
      Multiset.countP (fun i => odd i = true) (Finsupp.toMultiset r)
  rw [Finsupp.toMultiset_add, Multiset.countP_add]

/-- Adding a unit step at i increases the odd count by the parity of i. -/
theorem fsCnt_add_single {I : Type*} [LinearOrder I] (odd : I → Bool)
    (q : I →₀ ℕ) (i : I) :
    fsCnt odd (q + Finsupp.single i 1) = fsCnt odd q + fsPar (odd i) := by
  change Multiset.countP (fun j => odd j = true)
      (Finsupp.toMultiset (q + Finsupp.single i 1)) =
    Multiset.countP (fun j => odd j = true) (Finsupp.toMultiset q) +
      ite (odd i = true) 1 0
  rw [Finsupp.toMultiset_add_single_one, Multiset.countP_cons]

/-- The Koszul sorting sign is `(-1)` to the cross exponent. -/
theorem fsKap_eq_pow {I : Type*} [LinearOrder I] [DecidableEq I]
    (odd : I → Bool) (q r : I →₀ ℕ) :
    fsKap odd q r = (-1 : ℤ) ^ fsExp odd q r := by
  rw [bulkQDETRRCrossSign (fun i => if odd i then (1 : ℤ) else 0) q r]
  congr 1
  apply Finsupp.sum_congr
  intro j _
  congr 1
  apply Finsupp.sum_congr
  intro k _
  have hj : Odd ((fun i => if odd i then (1 : ℤ) else 0) j) ↔ odd j = true := by
    by_cases h : odd j = true <;> simp [h]
  have hk : Odd ((fun i => if odd i then (1 : ℤ) else 0) k) ↔ odd k = true := by
    by_cases h : odd k = true <;> simp [h]
  simp only [hj, hk]

/-- The cross exponent is additive in its first argument. -/
theorem fsExp_add_left {I : Type*} [LinearOrder I] (odd : I → Bool)
    (q r s : I →₀ ℕ) :
    fsExp odd (q + r) s = fsExp odd q s + fsExp odd r s := by
  rw [Finsupp.sum_add_index']
  · simp
  · intro j a b
    ring

/-- The cross exponent is additive in its second argument. -/
theorem fsExp_add_right {I : Type*} [LinearOrder I] (odd : I → Bool)
    (q r s : I →₀ ℕ) :
    fsExp odd q (r + s) = fsExp odd q r + fsExp odd q s := by
  calc fsExp odd q (r + s)
      = q.sum (fun j nj => nj * (r + s).sum (fun k nk =>
          if odd j = true ∧ odd k = true ∧ k < j then nk else 0)) := rfl
    _ = q.sum (fun j nj =>
          (nj * r.sum (fun k nk => if odd j = true ∧ odd k = true ∧ k < j then nk else 0) +
           nj * s.sum (fun k nk => if odd j = true ∧ odd k = true ∧ k < j then nk else 0))) := by
        apply Finsupp.sum_congr
        intro j _
        rw [Finsupp.sum_add_index' (fun k => by simp)
          (fun k a b => by split_ifs <;> ring), mul_add]
    _ = q.sum (fun j nj =>
          nj * r.sum (fun k nk => if odd j = true ∧ odd k = true ∧ k < j then nk else 0)) +
        q.sum (fun j nj =>
          nj * s.sum (fun k nk => if odd j = true ∧ odd k = true ∧ k < j then nk else 0)) := by
        simp only [Finsupp.sum, Finset.sum_add_distrib]
    _ = fsExp odd q r + fsExp odd q s := rfl

/-- Adding a least letter to the first monomial does not change the Koszul sign. -/
theorem fsKap_add_least_left {I : Type*} [LinearOrder I] [DecidableEq I]
    (odd : I → Bool) (i : I) (q r : I →₀ ℕ)
    (hr : ∀ k ∈ r.support, i ≤ k) :
    fsKap odd (q + Finsupp.single i 1) r = fsKap odd q r := by
  rw [fsKap_eq_pow, fsKap_eq_pow]
  congr 1
  rw [Finsupp.sum_add_index'
    (h := fun j nj => nj * (r.sum fun k nk =>
      if odd j = true ∧ odd k = true ∧ k < j then nk else 0))
    (fun j => by simp) (fun j a b => by ring)]
  rw [Finsupp.sum_single_index (by simp)]
  have hzero : (r.sum fun k nk =>
      if odd i = true ∧ odd k = true ∧ k < i then nk else 0) = 0 := by
    rw [Finsupp.sum_congr (g2 := fun _ _ => (0 : ℕ)) (by
      intro k hk
      have hki : ¬ k < i := not_lt_of_ge (hr k hk)
      simp [hki])]
    simp
  rw [hzero]
  simp

/-- Adding a least letter to the second monomial multiplies the Koszul sign by the odd
count of the first monomial. -/
theorem fsKap_add_least_right {I : Type*} [LinearOrder I] [DecidableEq I]
    (odd : I → Bool) (i : I) (q r : I →₀ ℕ)
    (hq : ∀ k ∈ q.support, i ≤ k) (hi : odd i = true → q i = 0) :
    fsKap odd q (r + Finsupp.single i 1) =
      (-1) ^ (fsPar (odd i) * fsCnt odd q) * fsKap odd q r := by
  rw [fsKap_eq_pow, fsKap_eq_pow, ← pow_add]
  congr 1
  rw [fsExp_add_right]
  have hsingle : fsExp odd q (Finsupp.single i 1) =
      fsPar (odd i) * fsCnt odd q := by
    have h1 : fsExp odd q (Finsupp.single i 1) =
        q.sum (fun j nj =>
          nj * if odd j = true ∧ odd i = true ∧ i < j then 1 else 0) := by
      apply Finsupp.sum_congr
      intro j _
      rw [Finsupp.sum_single_index (by simp)]
    rw [h1]
    by_cases hodd : odd i = true
    · rw [Finsupp.sum_congr (g1 := fun j nj =>
          nj * if odd j = true ∧ odd i = true ∧ i < j then 1 else 0)
        (g2 := fun j nj => if odd j = true then nj else 0)]
      · simp only [hodd, if_true, true_and, one_mul]
        rw [bulkQDETRRCountPToMultiset (fun j : I => odd j = true) q]
      · intro j hj
        have hji : j ≠ i := by
          intro h
          subst h
          exact (Finsupp.mem_support_iff.mp hj) (hi hodd)
        have hij : i < j := lt_of_le_of_ne (hq j hj) (Ne.symm hji)
        by_cases hjodd : odd j = true <;> simp [hjodd, hodd, hij]
    · have hzero : (q.sum (fun j nj =>
          nj * if odd j = true ∧ odd i = true ∧ i < j then 1 else 0)) = 0 := by
        rw [Finsupp.sum_congr (g2 := fun _ _ => (0 : ℕ)) (by
          intro j _; simp [hodd])]
        simp
      rw [hzero]
      simp [hodd]
  rw [hsingle, Nat.add_comm]

/-- Associativity of the Koszul sorting sign in the cross exponent. -/
theorem fsKap_mul_assoc {I : Type*} [LinearOrder I] [DecidableEq I]
    (odd : I → Bool) (q r s : I →₀ ℕ) :
    fsKap odd q r * fsKap odd (q + r) s = fsKap odd r s * fsKap odd q (r + s) := by
  rw [fsKap_eq_pow, fsKap_eq_pow, fsKap_eq_pow, fsKap_eq_pow,
    ← pow_add, ← pow_add]
  congr 1
  rw [fsExp_add_left, fsExp_add_right]
  ring

/-- Commutativity of the Koszul sorting sign up to the odd counts, for squarefree odd
monomials. -/
theorem fsKap_comm {I : Type*} [LinearOrder I] [DecidableEq I] [Fintype I]
    (odd : I → Bool) (q r : I →₀ ℕ)
    (h : ∀ i, odd i = true → q i + r i ≤ 1) :
    fsKap odd q r = (-1) ^ (fsCnt odd q * fsCnt odd r) * fsKap odd r q := by
  rw [fsKap_eq_pow, fsKap_eq_pow, ← pow_add]
  have hpar := bulkQDETRRCrossParity odd q r h
  have hA : ((fsExp odd q r : ℕ) : ZMod 2) =
      ((fsExp odd q r + fsExp odd r q : ℕ) : ZMod 2) +
        ((fsExp odd r q : ℕ) : ZMod 2) := by
    have hB2 : ((fsExp odd r q : ℕ) : ZMod 2) +
        ((fsExp odd r q : ℕ) : ZMod 2) = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc ((fsExp odd r q : ℕ) : ZMod 2) + ((fsExp odd r q : ℕ) : ZMod 2)
          = (2 : ZMod 2) * ((fsExp odd r q : ℕ) : ZMod 2) := by ring
        _ = 0 := by rw [h2, zero_mul]
    calc ((fsExp odd q r : ℕ) : ZMod 2)
        = (((fsExp odd q r : ℕ) : ZMod 2) + ((fsExp odd r q : ℕ) : ZMod 2)) +
            ((fsExp odd r q : ℕ) : ZMod 2) := by
              rw [add_assoc, hB2, add_zero]
      _ = ((fsExp odd q r + fsExp odd r q : ℕ) : ZMod 2) +
            ((fsExp odd r q : ℕ) : ZMod 2) := by rw [Nat.cast_add]
  have hcast' : ((fsExp odd q r : ℕ) : ZMod 2) =
      ((fsCnt odd q * fsCnt odd r + fsExp odd r q : ℕ) : ZMod 2) := by
    have hparZ : ((fsExp odd q r + fsExp odd r q : ℕ) : ZMod 2) =
        ((fsCnt odd q * fsCnt odd r : ℕ) : ZMod 2) := by
      have hp : ((fsExp odd q r : ℕ) : ZMod 2) + ((fsExp odd r q : ℕ) : ZMod 2) =
          ((fsCnt odd q : ℕ) : ZMod 2) * ((fsCnt odd r : ℕ) : ZMod 2) := by
        have h1 := hpar
        rw [Nat.cast_add] at h1
        exact h1
      rw [Nat.cast_add, Nat.cast_mul]
      exact hp
    rw [Nat.cast_add]
    rw [hA]
    rw [hparZ]
  have hmod : fsExp odd q r % 2 = (fsCnt odd q * fsCnt odd r + fsExp odd r q) % 2 := by
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hcast'
    simpa using hc
  exact bulkQDETRRNegOnePowEqOfModTwo hmod

/-- Weighted Leibniz rule for a sum over splittings. -/
theorem antidiagonal_single_leibniz {I : Type*} [LinearOrder I] [DecidableEq I]
    (m : I →₀ ℕ) (i : I) (F : (I →₀ ℕ) → (I →₀ ℕ) → ℂ) :
    ((m i : ℂ) + 1) * ∑ q ∈ Finset.antidiagonal (m + Finsupp.single i 1), F q.1 q.2 =
      ∑ r ∈ Finset.antidiagonal m,
        (((r.1 i : ℂ) + 1) * F (r.1 + Finsupp.single i 1) r.2 +
          ((r.2 i : ℂ) + 1) * F r.1 (r.2 + Finsupp.single i 1)) := by
  have hterm : ∀ q ∈ Finset.antidiagonal (m + Finsupp.single i 1),
      ((m i : ℂ) + 1) * F q.1 q.2 =
        q.1 i • F q.1 q.2 + q.2 i • F q.1 q.2 := by
    intro q hq
    have hqsum : q.1 + q.2 = m + Finsupp.single i 1 :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have hqi : q.1 i + q.2 i = m i + 1 := by
      have := congrArg (fun f : I →₀ ℕ => f i) hqsum
      simpa [Finsupp.add_apply, Finsupp.single_eq_same] using this
    rw [show ((m i : ℂ) + 1) * F q.1 q.2 =
        ((q.1 i + q.2 i : ℕ) : ℂ) * F q.1 q.2 by
      rw [hqi, Nat.cast_add, Nat.cast_one]]
    simp only [Nat.cast_add, add_mul, nsmul_eq_mul]
  have hfst := Finsupp.sum_antidiagonal_add_single_nsmul_fst m i F
  have hsnd := Finsupp.sum_antidiagonal_add_single_nsmul_snd m i F
  calc ((m i : ℂ) + 1) * ∑ q ∈ Finset.antidiagonal (m + Finsupp.single i 1), F q.1 q.2
      = ∑ q ∈ Finset.antidiagonal (m + Finsupp.single i 1),
          ((m i : ℂ) + 1) * F q.1 q.2 := by
          rw [Finset.mul_sum]
    _ = ∑ q ∈ Finset.antidiagonal (m + Finsupp.single i 1),
          (((q.1 : I →₀ ℕ) i) • F q.1 q.2 + ((q.2 : I →₀ ℕ) i) • F q.1 q.2) :=
          Finset.sum_congr rfl hterm
    _ = (∑ q ∈ Finset.antidiagonal (m + Finsupp.single i 1),
            ((q.1 : I →₀ ℕ) i) • F q.1 q.2) +
          (∑ q ∈ Finset.antidiagonal (m + Finsupp.single i 1),
            ((q.2 : I →₀ ℕ) i) • F q.1 q.2) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ r ∈ Finset.antidiagonal m,
            (r.1 i + 1) • F (r.1 + Finsupp.single i 1) r.2) +
          (∑ r ∈ Finset.antidiagonal m,
            (r.2 i + 1) • F r.1 (r.2 + Finsupp.single i 1)) := by
          rw [hfst, hsnd]
    _ = ∑ r ∈ Finset.antidiagonal m,
          (((r.1 i + 1) • F (r.1 + Finsupp.single i 1) r.2) +
            ((r.2 i + 1) • F r.1 (r.2 + Finsupp.single i 1))) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ r ∈ Finset.antidiagonal m,
          (((r.1 i : ℂ) + 1) * F (r.1 + Finsupp.single i 1) r.2 +
            ((r.2 i : ℂ) + 1) * F r.1 (r.2 + Finsupp.single i 1)) := by
          apply Finset.sum_congr rfl
          intro r _
          simp only [nsmul_eq_mul]
          push_cast
          ring

/-- Reindexing a double antidiagonal sum: splitting the first part instead of the second. -/
theorem sum_antidiagonal_triple {D R : Type*} [AddCommMonoid D]
    [Finset.HasAntidiagonal D] [AddCommMonoid R]
    (d : D) (F : D → D → D → R) :
    (∑ p ∈ Finset.antidiagonal d, ∑ p' ∈ Finset.antidiagonal p.1,
        F p'.1 p'.2 p.2) =
      ∑ u ∈ Finset.antidiagonal d, ∑ e ∈ Finset.antidiagonal u.2,
        F u.1 e.1 e.2 := by
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  apply Finset.sum_bij'
    (fun x _ => (⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩ :
      Σ p : D × D, D × D))
    (fun y _ => (⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩ :
      Σ p : D × D, D × D))
  · intro x hx
    obtain ⟨⟨u, w⟩, ⟨v, z⟩⟩ := x
    have hx1 : u + w = d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).1
    have hx2 : v + z = u :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      calc v + (z + w) = (v + z) + w := (add_assoc v z w).symm
        _ = u + w := by rw [hx2]
        _ = d := hx1
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  · intro y hy
    obtain ⟨⟨u, w⟩, ⟨v, z⟩⟩ := y
    have hy1 : u + w = d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).1
    have hy2 : v + z = w :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).2
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      calc (u + v) + z = u + (v + z) := add_assoc u v z
        _ = u + w := by rw [hy2]
        _ = d := hy1
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  · intro x hx
    obtain ⟨⟨u, w⟩, ⟨v, z⟩⟩ := x
    have hx2 : v + z = u :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2
    show (⟨(v + z, w), (v, z)⟩ : Σ p : D × D, D × D) = ⟨(u, w), (v, z)⟩
    rw [hx2]
  · intro y hy
    obtain ⟨⟨u, w⟩, ⟨v, z⟩⟩ := y
    have hy2 : v + z = w :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).2
    show (⟨(u, v + z), (v, z)⟩ : Σ p : D × D, D × D) = ⟨(u, w), (v, z)⟩
    rw [hy2]
  · intro x _
    rfl

/-- Reindexing a double antidiagonal sum by splitting the second part of the outer
element. -/
theorem sum_antidiagonal_triple_right {D R : Type*} [AddCommMonoid D]
    [Finset.HasAntidiagonal D] [AddCommMonoid R]
    (d : D) (G : D → D → D → R) :
    (∑ p ∈ Finset.antidiagonal d, ∑ p' ∈ Finset.antidiagonal p.2,
        G p.1 p'.1 p'.2) =
      ∑ u ∈ Finset.antidiagonal d, ∑ e ∈ Finset.antidiagonal u.2,
        G e.1 u.1 e.2 := by
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  apply Finset.sum_bij'
    (fun x _ => (⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩ :
      Σ p : D × D, D × D))
    (fun y _ => (⟨(y.2.1, y.1.1 + y.2.2), (y.1.1, y.2.2)⟩ :
      Σ p : D × D, D × D))
  · intro x hx
    obtain ⟨⟨u, w⟩, ⟨v, z⟩⟩ := x
    have hx1 : u + w = d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).1
    have hx2 : v + z = w :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      calc v + (u + z) = (v + z) + u := by ac_rfl
        _ = w + u := by rw [hx2]
        _ = u + w := add_comm w u
        _ = d := hx1
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  · intro y hy
    obtain ⟨⟨u, w⟩, ⟨v, z⟩⟩ := y
    have hy1 : u + w = d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).1
    have hy2 : v + z = w :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).2
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      calc v + (u + z) = (v + z) + u := by ac_rfl
        _ = w + u := by rw [hy2]
        _ = u + w := add_comm w u
        _ = d := hy1
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  · intro x hx
    obtain ⟨⟨u, w⟩, ⟨v, z⟩⟩ := x
    have hx2 : v + z = w :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2
    show (⟨(u, v + z), (v, z)⟩ : Σ p : D × D, D × D) = ⟨(u, w), (v, z)⟩
    rw [hx2]
  · intro y hy
    obtain ⟨⟨u, w⟩, ⟨v, z⟩⟩ := y
    have hy2 : v + z = w :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).2
    show (⟨(u, v + z), (v, z)⟩ : Σ p : D × D, D × D) = ⟨(u, w), (v, z)⟩
    rw [hy2]
  · intro x _
    rfl

/-- The Koszul sorting sign of a pair with trivial second monomial is 1. -/
theorem fsKap_zero_right {I : Type*} [LinearOrder I] [DecidableEq I]
    (odd : I → Bool) (q : I →₀ ℕ) :
    fsKap odd q 0 = 1 := by
  rw [fsKap_eq_pow]
  have hzero : fsExp odd q 0 = 0 := by
    rw [Finsupp.sum_congr (g2 := fun _ _ => (0 : ℕ)) (by
      intro j _
      rw [Finsupp.sum_congr (g2 := fun _ _ => (0 : ℕ)) (by
        intro k _
        simp)]
      simp)]
    simp
  rw [hzero, pow_zero]

/-- Summing a basis expansion in the first pairing argument. -/
theorem pairing_sum_repr_left {I H : Type*} [Fintype I] [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis I ℂ H) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (x y : H) :
    (∑ o : I, b.repr x o * B (b o) y) = B x y := by
  conv_rhs => rw [← b.sum_repr x]
  rw [LinearMap.map_sum₂]
  apply Finset.sum_congr rfl
  intro o _
  rw [map_smul]
  rw [LinearMap.smul_apply]
  simp [smul_eq_mul]

/-- Summing a basis expansion in the second pairing argument. -/
theorem pairing_sum_repr_right {I H : Type*} [Fintype I] [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis I ℂ H) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (x y : H) :
    (∑ o : I, b.repr y o * B x (b o)) = B x y := by
  conv_rhs => rw [← b.sum_repr y]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [map_smul]
  simp [smul_eq_mul]

/-- A linear combination of vectors evaluated through the basis representation and the
pairing pulls out the coefficients. -/
theorem repr_pairing_sum_smul {I H A : Type*} [Fintype I] [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis I ℂ H) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (v : H) (w : I → ℂ)
    (s : Finset A) (c : A → ℂ) (u : A → H) :
    (∑ t, b.repr (∑ a ∈ s, c a • u a) t * w t * B (b t) v) =
      ∑ a ∈ s, c a * ∑ t, b.repr (u a) t * w t * B (b t) v := by
  have hval : ∀ t, b.repr (∑ a ∈ s, c a • u a) t =
      ∑ a ∈ s, c a * b.repr (u a) t := by
    intro t
    rw [map_sum]
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul]
    simp [Finsupp.smul_apply, smul_eq_mul]
  calc (∑ t, b.repr (∑ a ∈ s, c a • u a) t * w t * B (b t) v)
      = ∑ t, (∑ a ∈ s, c a * b.repr (u a) t) * w t * B (b t) v := by
          apply Finset.sum_congr rfl
          intro t _
          rw [hval t]
    _ = ∑ t, ∑ a ∈ s, (c a * b.repr (u a) t) * w t * B (b t) v := by
          apply Finset.sum_congr rfl
          intro t _
          simp only [Finset.sum_mul]
    _ = ∑ a ∈ s, ∑ t, (c a * b.repr (u a) t) * w t * B (b t) v := by
          rw [Finset.sum_comm]
    _ = ∑ a ∈ s, c a * ∑ t, b.repr (u a) t * w t * B (b t) v := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring

/-- Linearity of the pairing in its second argument over a finite sum of scalar multiples. -/
theorem pairing_sum_smul_right {H A : Type*} [AddCommGroup H] [Module ℂ H]
    (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (u : H) (s : Finset A) (c : A → ℂ) (v : A → H) :
    B u (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a * B u (v a) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  simp [smul_eq_mul]

/-- A weighted basis-coordinate pairing sum pulls scalar coefficients out of a linear
combination in its second vector argument. -/
theorem repr_pairing_sum_smul_right {I H A : Type*} [Fintype I] [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis I ℂ H) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (u : H) (w : I → ℂ)
    (s : Finset A) (c : A → ℂ) (v : A → H) :
    (∑ t, b.repr u t * w t * B (b t) (∑ a ∈ s, c a • v a)) =
      ∑ a ∈ s, c a * ∑ t, b.repr u t * w t * B (b t) (v a) := by
  have hB : ∀ t, B (b t) (∑ a ∈ s, c a • v a) =
      ∑ a ∈ s, c a * B (b t) (v a) :=
    fun t => pairing_sum_smul_right B (b t) s c v
  calc (∑ t, b.repr u t * w t * B (b t) (∑ a ∈ s, c a • v a))
      = ∑ t, b.repr u t * w t * (∑ a ∈ s, c a * B (b t) (v a)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [hB t]
    _ = ∑ t, ∑ a ∈ s, b.repr u t * w t * (c a * B (b t) (v a)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.mul_sum]
    _ = ∑ a ∈ s, ∑ t, b.repr u t * w t * (c a * B (b t) (v a)) := by
          rw [Finset.sum_comm]
    _ = ∑ a ∈ s, c a * ∑ t, b.repr u t * w t * B (b t) (v a) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring

/-- A weighted basis-coordinate pairing sum pulls a finite sum of vectors out without scalar
coefficients. -/
theorem repr_pairing_sum_smul_one {I H A : Type*} [Fintype I] [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis I ℂ H) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (v : H) (w : I → ℂ)
    (s : Finset A) (u : A → H) :
    (∑ t, b.repr (∑ a ∈ s, u a) t * w t * B (b t) v) =
      ∑ a ∈ s, ∑ t, b.repr (u a) t * w t * B (b t) v := by
  simpa using repr_pairing_sum_smul (b := b) (B := B) (v := v) (w := w)
    (s := s) (c := fun _ => (1 : ℂ)) (u := u)

/-- First half of the bulk step: the `e_i` in the first factor. -/
theorem fsUnit_bulk_first_half
    {I D H : Type*} [LinearOrder I] [AddCommMonoid D] [Finset.HasAntidiagonal D]
    [DecidableEq D] [AddCommGroup H] [Module ℂ H] [Fintype I]
    (b : Module.Basis I ℂ H) (odd : I → Bool) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (M : I → D → (I →₀ ℕ) → ℕ → H) (P : I → I → D → (I →₀ ℕ) → H)
    (hM0 : ∀ a d m, M a d m 0 = if d = 0 ∧ m = 0 then b a else 0)
    (hQDE : ∀ i a d m j, (∀ k ∈ m.support, i ≤ k) →
      (∀ k, odd k = true → m k + Finsupp.single i 1 k ≤ 1) →
      ((m i : ℂ) + 1) • M a d (m + Finsupp.single i 1) (j + 1) =
        ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal m,
          (fsKap odd q.1 q.2 : ℂ) • ∑ o : I, b.repr (P i a p.1 q.1) o • M o p.2 q.2 j)
    (N : ℕ) (a c : I) (d : D) (m1 : I →₀ ℕ) (i : I)
    (hm1 : ∀ k ∈ m1.support, i ≤ k)
    (hsq1 : ∀ k, odd k = true → m1 k ≤ 1)
    (hi1 : odd i = true → m1 i = 0) :
    (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
      (((r.1 i : ℂ) + 1) *
        ∑ j ∈ Finset.range (N + 2),
          (-1 : ℂ) ^ j * (fsKap odd (r.1 + Finsupp.single i 1) r.2 : ℂ) *
            ∑ t, b.repr (M a p.1 (r.1 + Finsupp.single i 1) j) t *
              (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
              B (b t) (M c p.2 r.2 ((N + 1) - j))))
    = - ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
        (fsKap odd v.1 v.2 : ℂ) *
          ∑ o : I, b.repr (P i a u.1 v.1) o * fsUnit b odd B M N o c u.2 v.2 := by
  classical
  let T : (D × D) → ((I →₀ ℕ) × (I →₀ ℕ)) → ℕ → ℂ :=
    fun p r j =>
      (-1 : ℂ) ^ j * (fsKap odd (r.1 + Finsupp.single i 1) r.2 : ℂ) *
        ∑ t, b.repr (M a p.1 (r.1 + Finsupp.single i 1) j) t *
          (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
          B (b t) (M c p.2 r.2 ((N + 1) - j))
  change (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
      (((r.1 i : ℂ) + 1) * ∑ j ∈ Finset.range (N + 2), T p r j)) = _
  have hT0 : ∀ p r, T p r 0 = 0 := by
    intro p r
    dsimp only [T]
    have hmne : r.1 + Finsupp.single i 1 ≠ 0 := by
      intro h
      have hh := congrArg (fun f : I →₀ ℕ => f i) h
      simp [Finsupp.single_eq_same] at hh
    have hMz : M a p.1 (r.1 + Finsupp.single i 1) 0 = 0 := by
      rw [hM0]
      rw [if_neg]
      rintro ⟨-, h0⟩
      exact hmne h0
    simp [hMz]
  have hstep1 : ∀ p ∈ Finset.antidiagonal d, ∀ r ∈ Finset.antidiagonal m1,
      ((r.1 i : ℂ) + 1) * ∑ j ∈ Finset.range (N + 2), T p r j =
        ∑ j' ∈ Finset.range (N + 1), (((r.1 i : ℂ) + 1) * T p r (j' + 1)) := by
    intro p hp r hr
    rw [Finset.sum_range_succ' (fun j => T p r j) (N + 1), hT0 p r, add_zero,
      Finset.mul_sum]
  have hterm : ∀ p ∈ Finset.antidiagonal d, ∀ r ∈ Finset.antidiagonal m1,
      ∀ j' ∈ Finset.range (N + 1),
      (((r.1 i : ℂ) + 1) * T p r (j' + 1)) =
        - ∑ p' ∈ Finset.antidiagonal p.1, ∑ q' ∈ Finset.antidiagonal r.1,
            (-1 : ℂ) ^ j' * (fsKap odd q'.1 (q'.2 + r.2) : ℂ) *
              (fsKap odd q'.2 r.2 : ℂ) *
              ∑ o : I, b.repr (P i a p'.1 q'.1) o *
                ∑ t, b.repr (M o p'.2 q'.2 j') t *
                  (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
                  B (b t) (M c p.2 r.2 (N - j')) := by
    intro p hp r hr j' hj'
    have hr_sum : r.1 + r.2 = m1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    have hsub : (N + 1) - (j' + 1) = N - j' := by
      simpa using Nat.succ_sub_succ N j'
    have hr_le : ∀ k, r.1 k ≤ m1 k := by
      intro k
      rw [← hr_sum, Finsupp.add_apply]
      exact Nat.le_add_right _ _
    have hr2_le : ∀ k, r.2 k ≤ m1 k := by
      intro k
      rw [← hr_sum, Finsupp.add_apply]
      exact Nat.le_add_left _ _
    have hmin : ∀ k ∈ r.1.support, i ≤ k := by
      intro k hk
      apply hm1 k
      have hkne : r.1 k ≠ 0 := Finsupp.mem_support_iff.mp hk
      exact Finsupp.mem_support_iff.mpr
        (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hkne) (hr_le k)))
    have hr2min : ∀ k ∈ r.2.support, i ≤ k := by
      intro k hk
      apply hm1 k
      have hkne : r.2 k ≠ 0 := Finsupp.mem_support_iff.mp hk
      exact Finsupp.mem_support_iff.mpr
        (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hkne) (hr2_le k)))
    have hsqr : ∀ k, odd k = true → r.1 k + Finsupp.single i 1 k ≤ 1 := by
      intro k hk
      by_cases hki : k = i
      · rw [hki] at hk ⊢
        rw [Finsupp.single_eq_same]
        have h1 := hr_le i
        have h2 : m1 i = 0 := hi1 hk
        have hr1z : r.1 i = 0 := by
          rw [h2] at h1
          exact Nat.eq_zero_of_le_zero h1
        rw [hr1z]
      · rw [Finsupp.single_eq_of_ne hki]
        have h1 := hr_le k
        have h2 := hsq1 k hk
        simpa using le_trans h1 h2
    have hQ := hQDE i a p.1 r.1 j' hmin hsqr
    have hlin : ((r.1 i : ℂ) + 1) * T p r (j' + 1) =
        (-1 : ℂ) ^ (j' + 1) * (fsKap odd (r.1 + Finsupp.single i 1) r.2 : ℂ) *
          ∑ t, b.repr (((r.1 i : ℂ) + 1) •
              M a p.1 (r.1 + Finsupp.single i 1) (j' + 1)) t *
            (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
            B (b t) (M c p.2 r.2 (N - j')) := by
      have hsum : ((r.1 i : ℂ) + 1) *
            (∑ t, b.repr (M a p.1 (r.1 + Finsupp.single i 1) (j' + 1)) t *
              (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
              B (b t) (M c p.2 r.2 (N - j')))
          = ∑ t, b.repr (((r.1 i : ℂ) + 1) •
                M a p.1 (r.1 + Finsupp.single i 1) (j' + 1)) t *
              (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
              B (b t) (M c p.2 r.2 (N - j')) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [map_smul]
        simp [Finsupp.smul_apply, smul_eq_mul]
        ring_nf
      dsimp only [T]
      rw [hsub]
      calc ((r.1 i : ℂ) + 1) *
            ((-1 : ℂ) ^ (j' + 1) *
              (fsKap odd (r.1 + Finsupp.single i 1) r.2 : ℂ) *
              ∑ t, b.repr (M a p.1 (r.1 + Finsupp.single i 1) (j' + 1)) t *
                (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
                B (b t) (M c p.2 r.2 (N - j')))
          = (-1 : ℂ) ^ (j' + 1) *
              (fsKap odd (r.1 + Finsupp.single i 1) r.2 : ℂ) *
              (((r.1 i : ℂ) + 1) *
                ∑ t, b.repr (M a p.1 (r.1 + Finsupp.single i 1) (j' + 1)) t *
                  (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
                  B (b t) (M c p.2 r.2 (N - j'))) := by ring
        _ = (-1 : ℂ) ^ (j' + 1) *
              (fsKap odd (r.1 + Finsupp.single i 1) r.2 : ℂ) *
              ∑ t, b.repr (((r.1 i : ℂ) + 1) •
                  M a p.1 (r.1 + Finsupp.single i 1) (j' + 1)) t *
                (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
                B (b t) (M c p.2 r.2 (N - j')) := by rw [hsum]
    rw [hlin, hQ]
    set hv : H := M c p.2 r.2 (N - j') with hhv
    set hw : I → ℂ := fun t => (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) with hhw
    have hpull1 : (∑ t, b.repr (∑ p' ∈ Finset.antidiagonal p.1,
          ∑ q' ∈ Finset.antidiagonal r.1,
            (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
              b.repr (P i a p'.1 q'.1) o • M o p'.2 q'.2 j') t *
          hw t * B (b t) hv)
        = ∑ p' ∈ Finset.antidiagonal p.1, ∑ t,
            b.repr (∑ q' ∈ Finset.antidiagonal r.1,
              (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
                b.repr (P i a p'.1 q'.1) o • M o p'.2 q'.2 j') t *
            hw t * B (b t) hv := by
      exact repr_pairing_sum_smul_one (b := b) (B := B) (v := hv) (w := hw)
        (s := Finset.antidiagonal p.1)
        (u := fun p' : D × D => ∑ q' ∈ Finset.antidiagonal r.1,
          (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
            b.repr (P i a p'.1 q'.1) o • M o p'.2 q'.2 j')
    have hpull2 : ∀ p' : D × D,
        (∑ t, b.repr (∑ q' ∈ Finset.antidiagonal r.1,
            (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
              b.repr (P i a p'.1 q'.1) o • M o p'.2 q'.2 j') t *
            hw t * B (b t) hv)
        = ∑ q' ∈ Finset.antidiagonal r.1,
            (fsKap odd q'.1 q'.2 : ℂ) *
              ∑ t, b.repr (∑ o : I,
                  b.repr (P i a p'.1 q'.1) o • M o p'.2 q'.2 j') t *
                hw t * B (b t) hv := by
      intro p'
      exact repr_pairing_sum_smul (b := b) (B := B) (v := hv) (w := hw)
        (s := Finset.antidiagonal r.1)
        (c := fun q' : (I →₀ ℕ) × (I →₀ ℕ) => (fsKap odd q'.1 q'.2 : ℂ))
        (u := fun q' : (I →₀ ℕ) × (I →₀ ℕ) => ∑ o : I,
          b.repr (P i a p'.1 q'.1) o • M o p'.2 q'.2 j')
    have hpull3 : ∀ p' : D × D, ∀ q' : (I →₀ ℕ) × (I →₀ ℕ),
        (∑ t, b.repr (∑ o : I,
            b.repr (P i a p'.1 q'.1) o • M o p'.2 q'.2 j') t *
            hw t * B (b t) hv)
        = ∑ o : I, b.repr (P i a p'.1 q'.1) o *
            ∑ t, b.repr (M o p'.2 q'.2 j') t * hw t * B (b t) hv := by
      intro p' q'
      exact repr_pairing_sum_smul (b := b) (B := B) (v := hv) (w := hw)
        (s := Finset.univ)
        (c := fun o : I => b.repr (P i a p'.1 q'.1) o)
        (u := fun o : I => M o p'.2 q'.2 j')
    have hprod : ∀ q' ∈ Finset.antidiagonal r.1,
        (fsKap odd r.1 r.2 : ℂ) * (fsKap odd q'.1 q'.2 : ℂ) =
          (fsKap odd q'.1 (q'.2 + r.2) : ℂ) * (fsKap odd q'.2 r.2 : ℂ) := by
      intro q' hq'
      have hqsum : q'.1 + q'.2 = r.1 :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp hq'
      have hz : fsKap odd r.1 r.2 * fsKap odd q'.1 q'.2 =
          fsKap odd q'.1 (q'.2 + r.2) * fsKap odd q'.2 r.2 := by
        rw [← hqsum,
          mul_comm (fsKap odd (q'.1 + q'.2) r.2) (fsKap odd q'.1 q'.2)]
        rw [fsKap_mul_assoc odd q'.1 q'.2 r.2]
        ring
      calc (fsKap odd r.1 r.2 : ℂ) * (fsKap odd q'.1 q'.2 : ℂ)
          = ((fsKap odd r.1 r.2 * fsKap odd q'.1 q'.2 : ℤ) : ℂ) := by
              push_cast
              ring
        _ = ((fsKap odd q'.1 (q'.2 + r.2) * fsKap odd q'.2 r.2 : ℤ) : ℂ) := by
              rw [hz]
        _ = (fsKap odd q'.1 (q'.2 + r.2) : ℂ) * (fsKap odd q'.2 r.2 : ℂ) := by
              push_cast
              ring
    have hmain : (-1 : ℂ) ^ j' * (fsKap odd r.1 r.2 : ℂ) *
        (∑ t, b.repr (∑ p' ∈ Finset.antidiagonal p.1,
            ∑ q' ∈ Finset.antidiagonal r.1,
              (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
                b.repr (P i a p'.1 q'.1) o • M o p'.2 q'.2 j') t *
          hw t * B (b t) hv)
        = ∑ p' ∈ Finset.antidiagonal p.1, ∑ q' ∈ Finset.antidiagonal r.1,
            (-1 : ℂ) ^ j' * (fsKap odd q'.1 (q'.2 + r.2) : ℂ) *
              (fsKap odd q'.2 r.2 : ℂ) *
              ∑ o : I, b.repr (P i a p'.1 q'.1) o *
                ∑ t, b.repr (M o p'.2 q'.2 j') t * hw t * B (b t) hv := by
      rw [hpull1]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p' hp'
      rw [hpull2 p']
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q' hq'
      rw [hpull3 p' q']
      rw [show (-1 : ℂ) ^ j' * (fsKap odd r.1 r.2 : ℂ) *
            ((fsKap odd q'.1 q'.2 : ℂ) *
              ∑ o : I, b.repr (P i a p'.1 q'.1) o *
                ∑ t, b.repr (M o p'.2 q'.2 j') t * hw t * B (b t) hv)
          = (-1 : ℂ) ^ j' *
            ((fsKap odd r.1 r.2 : ℂ) * (fsKap odd q'.1 q'.2 : ℂ)) *
            ∑ o : I, b.repr (P i a p'.1 q'.1) o *
              ∑ t, b.repr (M o p'.2 q'.2 j') t * hw t * B (b t) hv from by ring]
      rw [hprod q' hq']
      ring
    have hneg : ∀ z : ℂ,
        (-1 : ℂ) ^ (j' + 1) * (fsKap odd r.1 r.2 : ℂ) * z =
          - ((-1 : ℂ) ^ j' * (fsKap odd r.1 r.2 : ℂ) * z) := by
      intro z
      rw [show (-1 : ℂ) ^ (j' + 1) = (-1 : ℂ) ^ j' * (-1) from pow_succ _ _]
      ring
    rw [fsKap_add_least_left odd i r.1 r.2 hr2min]
    rw [hneg]
    rw [hmain]
  let Term : D → D → D → (I →₀ ℕ) → (I →₀ ℕ) → (I →₀ ℕ) → ℕ → ℂ :=
    fun p1 p2 p3 q1 q2 q3 j' =>
      (-1 : ℂ) ^ j' * (fsKap odd q1 (q2 + q3) : ℂ) *
        (fsKap odd q2 q3 : ℂ) *
        ∑ o : I, b.repr (P i a p1 q1) o *
          ∑ t, b.repr (M o p2 q2 j') t *
            (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd q3) *
            B (b t) (M c p3 q3 (N - j'))
  let Body : I → D → D → (I →₀ ℕ) → (I →₀ ℕ) → ℕ → ℂ :=
    fun o p1 p2 q1 q2 j' =>
      (-1 : ℂ) ^ j' * (fsKap odd q1 q2 : ℂ) *
        ∑ t, b.repr (M o p1 q1 j') t *
          (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd q2) *
          B (b t) (M c p2 q2 (N - j'))
  have hTerm_eq : ∀ p1 p2 p3 q1 q2 q3 j',
      Term p1 p2 p3 q1 q2 q3 j' =
        (fsKap odd q1 (q2 + q3) : ℂ) *
          ∑ o : I, b.repr (P i a p1 q1) o * Body o p2 p3 q2 q3 j' := by
    intro p1 p2 p3 q1 q2 q3 j'
    dsimp only [Term, Body]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    apply Finset.sum_congr rfl
    intro x _
    rw [show (if odd x = true then (1 : ℕ) else 0) * fsCnt odd q3 =
        fsCnt odd q3 * (if odd x = true then (1 : ℕ) else 0) from Nat.mul_comm _ _]
    ring
  have hstep2 :
      (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
        ∑ j' ∈ Finset.range (N + 1), ∑ p' ∈ Finset.antidiagonal p.1,
          ∑ q' ∈ Finset.antidiagonal r.1,
            (-1 : ℂ) ^ j' * (fsKap odd q'.1 (q'.2 + r.2) : ℂ) *
              (fsKap odd q'.2 r.2 : ℂ) *
              ∑ o : I, b.repr (P i a p'.1 q'.1) o *
                ∑ t, b.repr (M o p'.2 q'.2 j') t *
                  (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
                  B (b t) (M c p.2 r.2 (N - j')))
      = ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
          (fsKap odd v.1 v.2 : ℂ) *
            ∑ o : I, b.repr (P i a u.1 v.1) o * fsUnit b odd B M N o c u.2 v.2 := by
    calc
      (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
        ∑ j' ∈ Finset.range (N + 1), ∑ p' ∈ Finset.antidiagonal p.1,
          ∑ q' ∈ Finset.antidiagonal r.1,
            (-1 : ℂ) ^ j' * (fsKap odd q'.1 (q'.2 + r.2) : ℂ) *
              (fsKap odd q'.2 r.2 : ℂ) *
              ∑ o : I, b.repr (P i a p'.1 q'.1) o *
                ∑ t, b.repr (M o p'.2 q'.2 j') t *
                  (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
                  B (b t) (M c p.2 r.2 (N - j')))
        = ∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
            ∑ p' ∈ Finset.antidiagonal p.1, ∑ j' ∈ Finset.range (N + 1),
              ∑ q' ∈ Finset.antidiagonal r.1,
                Term p'.1 p'.2 p.2 q'.1 q'.2 r.2 j' := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_comm]
        _ = ∑ p ∈ Finset.antidiagonal d, ∑ p' ∈ Finset.antidiagonal p.1,
            ∑ r ∈ Finset.antidiagonal m1, ∑ j' ∈ Finset.range (N + 1),
              ∑ q' ∈ Finset.antidiagonal r.1,
                Term p'.1 p'.2 p.2 q'.1 q'.2 r.2 j' := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_comm]
        _ = ∑ p ∈ Finset.antidiagonal d, ∑ p' ∈ Finset.antidiagonal p.1,
            ∑ r ∈ Finset.antidiagonal m1, ∑ q' ∈ Finset.antidiagonal r.1,
              ∑ j' ∈ Finset.range (N + 1),
                Term p'.1 p'.2 p.2 q'.1 q'.2 r.2 j' := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro p' hp'
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_comm]
        _ = ∑ u ∈ Finset.antidiagonal d, ∑ e ∈ Finset.antidiagonal u.2,
            ∑ r ∈ Finset.antidiagonal m1, ∑ q' ∈ Finset.antidiagonal r.1,
              ∑ j' ∈ Finset.range (N + 1),
                Term u.1 e.1 e.2 q'.1 q'.2 r.2 j' := by
            exact sum_antidiagonal_triple d (fun p1 p2 p3 =>
              ∑ r ∈ Finset.antidiagonal m1, ∑ q' ∈ Finset.antidiagonal r.1,
                ∑ j' ∈ Finset.range (N + 1),
                  Term p1 p2 p3 q'.1 q'.2 r.2 j')
        _ = ∑ u ∈ Finset.antidiagonal d, ∑ e ∈ Finset.antidiagonal u.2,
            ∑ v ∈ Finset.antidiagonal m1, ∑ s ∈ Finset.antidiagonal v.2,
              ∑ j' ∈ Finset.range (N + 1),
                Term u.1 e.1 e.2 v.1 s.1 s.2 j' := by
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro e he
            exact sum_antidiagonal_triple m1 (fun r1 r2 r3 =>
              ∑ j' ∈ Finset.range (N + 1),
                Term u.1 e.1 e.2 r1 r2 r3 j')
        _ = ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
            ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
              ∑ j' ∈ Finset.range (N + 1),
                Term u.1 e.1 e.2 v.1 s.1 s.2 j' := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [Finset.sum_comm]
        _ = ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
              (fsKap odd v.1 v.2 : ℂ) *
                ∑ o : I, b.repr (P i a u.1 v.1) o * fsUnit b odd B M N o c u.2 v.2 := by
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro v hv
            have hfs : ∀ o : I, fsUnit b odd B M N o c u.2 v.2 =
                ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
                  ∑ j' ∈ Finset.range (N + 1),
                    Body o e.1 e.2 s.1 s.2 j' := by
              intro o
              dsimp only [Body]
            symm
            calc
              (fsKap odd v.1 v.2 : ℂ) *
                  ∑ o : I, b.repr (P i a u.1 v.1) o *
                    fsUnit b odd B M N o c u.2 v.2
                = ∑ o : I, (fsKap odd v.1 v.2 : ℂ) *
                    (b.repr (P i a u.1 v.1) o *
                      ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
                        ∑ j' ∈ Finset.range (N + 1),
                          Body o e.1 e.2 s.1 s.2 j') := by
                    rw [Finset.mul_sum]
                _ = ∑ o : I, ∑ e ∈ Finset.antidiagonal u.2,
                      ∑ s ∈ Finset.antidiagonal v.2,
                        ∑ j' ∈ Finset.range (N + 1),
                          (fsKap odd v.1 v.2 : ℂ) *
                            (b.repr (P i a u.1 v.1) o *
                              Body o e.1 e.2 s.1 s.2 j') := by
                    apply Finset.sum_congr rfl
                    intro o _
                    simp only [Finset.mul_sum]
                _ = ∑ e ∈ Finset.antidiagonal u.2,
                      ∑ s ∈ Finset.antidiagonal v.2,
                        ∑ j' ∈ Finset.range (N + 1), ∑ o : I,
                          (fsKap odd v.1 v.2 : ℂ) *
                            (b.repr (P i a u.1 v.1) o *
                              Body o e.1 e.2 s.1 s.2 j') := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl
                    intro e he
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl
                    intro s hs
                    rw [Finset.sum_comm]
                _ = ∑ e ∈ Finset.antidiagonal u.2,
                      ∑ s ∈ Finset.antidiagonal v.2,
                        ∑ j' ∈ Finset.range (N + 1),
                          Term u.1 e.1 e.2 v.1 s.1 s.2 j' := by
                    apply Finset.sum_congr rfl
                    intro e he
                    apply Finset.sum_congr rfl
                    intro s hs
                    apply Finset.sum_congr rfl
                    intro j' hj'
                    rw [hTerm_eq]
                    have hs_sum : s.1 + s.2 = v.2 :=
                      Finset.HasAntidiagonal.mem_antidiagonal.mp hs
                    rw [hs_sum]
                    rw [Finset.mul_sum]
  calc (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
      (((r.1 i : ℂ) + 1) * ∑ j ∈ Finset.range (N + 2), T p r j))
      = ∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
          ∑ j' ∈ Finset.range (N + 1), (((r.1 i : ℂ) + 1) * T p r (j' + 1)) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro r hr
          exact hstep1 p hp r hr
    _ = ∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
          ∑ j' ∈ Finset.range (N + 1),
            - ∑ p' ∈ Finset.antidiagonal p.1, ∑ q' ∈ Finset.antidiagonal r.1,
                (-1 : ℂ) ^ j' * (fsKap odd q'.1 (q'.2 + r.2) : ℂ) *
                  (fsKap odd q'.2 r.2 : ℂ) *
                  ∑ o : I, b.repr (P i a p'.1 q'.1) o *
                    ∑ t, b.repr (M o p'.2 q'.2 j') t *
                      (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
                      B (b t) (M c p.2 r.2 (N - j')) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro j' hj'
          exact hterm p hp r hr j' hj'
    _ = - ∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
          ∑ j' ∈ Finset.range (N + 1), ∑ p' ∈ Finset.antidiagonal p.1,
            ∑ q' ∈ Finset.antidiagonal r.1,
              (-1 : ℂ) ^ j' * (fsKap odd q'.1 (q'.2 + r.2) : ℂ) *
                (fsKap odd q'.2 r.2 : ℂ) *
                ∑ o : I, b.repr (P i a p'.1 q'.1) o *
                  ∑ t, b.repr (M o p'.2 q'.2 j') t *
                    (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd r.2) *
                    B (b t) (M c p.2 r.2 (N - j')) := by
          simp only [Finset.sum_neg_distrib]
    _ = - ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
          (fsKap odd v.1 v.2 : ℂ) *
            ∑ o : I, b.repr (P i a u.1 v.1) o * fsUnit b odd B M N o c u.2 v.2 := by
          rw [hstep2]

/-- Regrouping the Koszul sign when a split bulk monomial is moved to the front. -/
theorem fsKap_mul_split {I : Type*} [LinearOrder I] [DecidableEq I] [Fintype I]
    (odd : I → Bool) (r1 q1 q2 : I →₀ ℕ)
    (hsq : ∀ k, odd k = true → r1 k + q1 k ≤ 1) :
    fsKap odd r1 (q1 + q2) * fsKap odd q1 q2 =
      (-1 : ℤ) ^ (fsCnt odd r1 * fsCnt odd q1) *
        (fsKap odd q1 (r1 + q2) * fsKap odd r1 q2) := by
  have h1 := fsKap_mul_assoc odd q1 r1 q2
  have hcomm := fsKap_comm odd r1 q1 hsq
  have h2 := fsKap_mul_assoc odd r1 q1 q2
  calc fsKap odd r1 (q1 + q2) * fsKap odd q1 q2
      = fsKap odd q1 q2 * fsKap odd r1 (q1 + q2) := by ring
    _ = fsKap odd r1 q1 * fsKap odd (r1 + q1) q2 := by rw [← h2]
    _ = ((-1 : ℤ) ^ (fsCnt odd r1 * fsCnt odd q1) * fsKap odd q1 r1) *
          fsKap odd (r1 + q1) q2 := by rw [hcomm]
    _ = (-1 : ℤ) ^ (fsCnt odd r1 * fsCnt odd q1) *
          (fsKap odd q1 r1 * fsKap odd (q1 + r1) q2) := by
          rw [add_comm r1 q1]; ring
    _ = (-1 : ℤ) ^ (fsCnt odd r1 * fsCnt odd q1) *
          (fsKap odd r1 q2 * fsKap odd q1 (r1 + q2)) := by rw [h1]
    _ = (-1 : ℤ) ^ (fsCnt odd r1 * fsCnt odd q1) *
          (fsKap odd q1 (r1 + q2) * fsKap odd r1 q2) := by ring

/-- A parity identity for the signs in the second half of the bulk step. -/
theorem sign_exp_mod_two (pa pi cr cq pt : ℕ) (h : (pa + cr + pt) % 2 = 0) :
    (pi * cr + cr * cq + pt * (cq + pi)) % 2 =
      (pi * pa + pa * cq) % 2 := by
  have hcast : ((pa + cr + pt : ℕ) : ZMod 2) = 0 := by
    have h' : ((pa + cr + pt : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
      rw [ZMod.natCast_eq_natCast_iff']
      simpa using h
    simpa using h'
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hT : (pt : ZMod 2) = (pa : ZMod 2) + (cr : ZMod 2) := by
    have hcast' : (pa : ZMod 2) + (cr : ZMod 2) + (pt : ZMod 2) = 0 := by
      simpa using hcast
    linear_combination hcast' - ((pa : ZMod 2) + (cr : ZMod 2)) * h2
  have hgoal : (((pi * cr + cr * cq + pt * (cq + pi)) : ℕ) : ZMod 2) =
      (((pi * pa + pa * cq) : ℕ) : ZMod 2) := by
    push_cast
    rw [hT]
    linear_combination (((pi : ZMod 2) * (cr : ZMod 2)) +
      ((cr : ZMod 2) * (cq : ZMod 2))) * h2
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hgoal

/-- Product form of the parity identity for the signs in the second half. -/
theorem sign_prod_eq_aux (pa pi cr cq cq2 pt : ℕ) (h : (pa + cr + pt) % 2 = 0) :
    ((-1 : ℂ) ^ (pi * cr) * (-1 : ℂ) ^ (cr * cq)) *
        (-1 : ℂ) ^ (pt * (cq + cq2 + pi)) =
      ((-1 : ℂ) ^ (pi * pa) * (-1 : ℂ) ^ (pa * cq)) *
        (-1 : ℂ) ^ (pt * cq2) := by
  have hbase := sign_exp_mod_two pa pi cr cq pt h
  have hmod : (pi * cr + cr * cq + pt * (cq + cq2 + pi)) % 2 =
      (pi * pa + pa * cq + pt * cq2) % 2 := by
    have hbaseZ : ((pi * cr + cr * cq + pt * (cq + pi) : ℕ) : ZMod 2) =
        ((pi * pa + pa * cq : ℕ) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hbase
    have hZ : ((pi * cr + cr * cq + pt * (cq + cq2 + pi) : ℕ) : ZMod 2) =
        ((pi * pa + pa * cq + pt * cq2 : ℕ) : ZMod 2) := by
      have hb := hbaseZ
      push_cast at hb
      push_cast
      linear_combination hb
    exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hZ
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact bulkQDETRRNegOnePowEqOfModTwo hmod

/-- Second half of the bulk step: the `e_i` in the second factor. -/
theorem fsUnit_bulk_second_half
    {I D H : Type*} [LinearOrder I] [AddCommMonoid D] [Finset.HasAntidiagonal D]
    [DecidableEq D] [AddCommGroup H] [Module ℂ H] [Fintype I]
    (b : Module.Basis I ℂ H) (odd : I → Bool) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (M : I → D → (I →₀ ℕ) → ℕ → H) (P : I → I → D → (I →₀ ℕ) → H)
    (hM0 : ∀ a d m, M a d m 0 = if d = 0 ∧ m = 0 then b a else 0)
    (hMpar : ∀ a d m j t, b.repr (M a d m j) t ≠ 0 →
      (fsPar (odd a) + fsCnt odd m + fsPar (odd t)) % 2 = 0)
    (hQDE : ∀ i a d m j, (∀ k ∈ m.support, i ≤ k) →
      (∀ k, odd k = true → m k + Finsupp.single i 1 k ≤ 1) →
      ((m i : ℂ) + 1) • M a d (m + Finsupp.single i 1) (j + 1) =
        ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal m,
          (fsKap odd q.1 q.2 : ℂ) • ∑ o : I, b.repr (P i a p.1 q.1) o • M o p.2 q.2 j)
    (N : ℕ) (a c : I) (d : D) (m1 : I →₀ ℕ) (i : I)
    (hm1 : ∀ k ∈ m1.support, i ≤ k)
    (hsq1 : ∀ k, odd k = true → m1 k ≤ 1)
    (hi1 : odd i = true → m1 i = 0) :
    (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
      (((r.2 i : ℂ) + 1) *
        ∑ j ∈ Finset.range (N + 2),
          (-1 : ℂ) ^ j * (fsKap odd r.1 (r.2 + Finsupp.single i 1) : ℂ) *
            ∑ t, b.repr (M a p.1 r.1 j) t *
              (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd (r.2 + Finsupp.single i 1)) *
              B (b t) (M c p.2 (r.2 + Finsupp.single i 1) ((N + 1) - j))))
    = (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
        ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
          (fsKap odd v.1 v.2 : ℂ) *
            ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
              b.repr (P i c u.1 v.1) o * fsUnit b odd B M N a o u.2 v.2 := by
  classical
  let T : (D × D) → ((I →₀ ℕ) × (I →₀ ℕ)) → ℕ → ℂ :=
    fun p r j =>
      (-1 : ℂ) ^ j * (fsKap odd r.1 (r.2 + Finsupp.single i 1) : ℂ) *
        ∑ t, b.repr (M a p.1 r.1 j) t *
          (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd (r.2 + Finsupp.single i 1)) *
          B (b t) (M c p.2 (r.2 + Finsupp.single i 1) ((N + 1) - j))
  let Body2 : I → D → D → (I →₀ ℕ) → (I →₀ ℕ) → ℕ → ℂ :=
    fun o p1 p2 q1 q2 j' =>
      (-1 : ℂ) ^ j' * (fsKap odd q1 q2 : ℂ) *
        ∑ t, b.repr (M a p1 q1 j') t *
          (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd q2) *
          B (b t) (M o p2 q2 (N - j'))
  let Term2 : D → D → D → (I →₀ ℕ) → (I →₀ ℕ) → (I →₀ ℕ) → ℕ → ℂ :=
    fun u1 e1 e2 v1 s1 s2 j' =>
      (-1 : ℂ) ^ j' * (fsKap odd v1 (s1 + s2) : ℂ) *
        (fsKap odd s1 s2 : ℂ) *
        ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v1)) *
          b.repr (P i c u1 v1) o *
          ∑ t, b.repr (M a e1 s1 j') t *
            (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd s2) *
            B (b t) (M o e2 s2 (N - j'))
  change (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
      (((r.2 i : ℂ) + 1) * ∑ j ∈ Finset.range (N + 2), T p r j)) = _
  have hTlast : ∀ p r, T p r (N + 1) = 0 := by
    intro p r
    dsimp only [T]
    have hmne : r.2 + Finsupp.single i 1 ≠ 0 := by
      intro h
      have hh := congrArg (fun f : I →₀ ℕ => f i) h
      simp [Finsupp.single_eq_same] at hh
    have hMz : M c p.2 (r.2 + Finsupp.single i 1) 0 = 0 := by
      rw [hM0]
      rw [if_neg]
      rintro ⟨-, h0⟩
      exact hmne h0
    rw [Nat.sub_self]
    simp [hMz]
  have hstep1 : ∀ p ∈ Finset.antidiagonal d, ∀ r ∈ Finset.antidiagonal m1,
      (((r.2 i : ℂ) + 1) * ∑ j ∈ Finset.range (N + 2), T p r j) =
        ∑ j ∈ Finset.range (N + 1), (((r.2 i : ℂ) + 1) * T p r j) := by
    intro p hp r hr
    rw [Finset.sum_range_succ (fun j => T p r j) (N + 1), hTlast p r, add_zero,
      Finset.mul_sum]
  have hterm : ∀ p ∈ Finset.antidiagonal d, ∀ r ∈ Finset.antidiagonal m1,
      ∀ j ∈ Finset.range (N + 1),
      (((r.2 i : ℂ) + 1) * T p r j) =
        (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
          ∑ p' ∈ Finset.antidiagonal p.2, ∑ q' ∈ Finset.antidiagonal r.2,
            Term2 p'.1 p.1 p'.2 q'.1 r.1 q'.2 j := by
    intro p hp r hr j hj
    have hr_sum : r.1 + r.2 = m1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    have hj_le : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hindex : (N + 1) - j = (N - j) + 1 := by omega
    have hr_le : ∀ k, r.1 k ≤ m1 k := by
      intro k
      rw [← hr_sum, Finsupp.add_apply]
      exact Nat.le_add_right _ _
    have hr2_le : ∀ k, r.2 k ≤ m1 k := by
      intro k
      rw [← hr_sum, Finsupp.add_apply]
      exact Nat.le_add_left _ _
    have hmin_r1 : ∀ k ∈ r.1.support, i ≤ k := by
      intro k hk
      apply hm1 k
      have hkne : r.1 k ≠ 0 := Finsupp.mem_support_iff.mp hk
      exact Finsupp.mem_support_iff.mpr
        (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hkne) (hr_le k)))
    have hmin_r2 : ∀ k ∈ r.2.support, i ≤ k := by
      intro k hk
      apply hm1 k
      have hkne : r.2 k ≠ 0 := Finsupp.mem_support_iff.mp hk
      exact Finsupp.mem_support_iff.mpr
        (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hkne) (hr2_le k)))
    have hzero_r1 : odd i = true → r.1 i = 0 := by
      intro hodd
      have hle := hr_le i
      rw [hi1 hodd] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hsq_r2 : ∀ k, odd k = true → r.2 k + Finsupp.single i 1 k ≤ 1 := by
      intro k hk
      by_cases hki : k = i
      · rw [hki] at hk ⊢
        rw [Finsupp.single_eq_same]
        have h1 := hr2_le i
        have h2 : m1 i = 0 := hi1 hk
        have hr2z : r.2 i = 0 := by
          rw [h2] at h1
          exact Nat.eq_zero_of_le_zero h1
        rw [hr2z]
      · rw [Finsupp.single_eq_of_ne hki]
        have h1 := hr2_le k
        have h2 := hsq1 k hk
        simpa using le_trans h1 h2
    have hQ := hQDE i c p.2 r.2 (N - j) hmin_r2 hsq_r2
    have hlin : (((r.2 i : ℂ) + 1) * T p r j) =
        (-1 : ℂ) ^ j * (fsKap odd r.1 (r.2 + Finsupp.single i 1) : ℂ) *
          ∑ t, b.repr (M a p.1 r.1 j) t *
            (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd (r.2 + Finsupp.single i 1)) *
            B (b t) (((r.2 i : ℂ) + 1) •
              M c p.2 (r.2 + Finsupp.single i 1) ((N + 1) - j)) := by
      have hsum : ((r.2 i : ℂ) + 1) *
            (∑ t, b.repr (M a p.1 r.1 j) t *
              (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd (r.2 + Finsupp.single i 1)) *
              B (b t) (M c p.2 (r.2 + Finsupp.single i 1) ((N + 1) - j)))
          = ∑ t, b.repr (M a p.1 r.1 j) t *
              (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd (r.2 + Finsupp.single i 1)) *
              B (b t) (((r.2 i : ℂ) + 1) •
                M c p.2 (r.2 + Finsupp.single i 1) ((N + 1) - j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [map_smul]
        simp [smul_eq_mul]
        ring_nf
      dsimp only [T]
      calc (((r.2 i : ℂ) + 1) *
            ((-1 : ℂ) ^ j *
              (fsKap odd r.1 (r.2 + Finsupp.single i 1) : ℂ) *
              ∑ t, b.repr (M a p.1 r.1 j) t *
                (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd (r.2 + Finsupp.single i 1)) *
                B (b t) (M c p.2 (r.2 + Finsupp.single i 1) ((N + 1) - j))))
          = (-1 : ℂ) ^ j *
              (fsKap odd r.1 (r.2 + Finsupp.single i 1) : ℂ) *
              (((r.2 i : ℂ) + 1) *
                ∑ t, b.repr (M a p.1 r.1 j) t *
                  (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd (r.2 + Finsupp.single i 1)) *
                  B (b t) (M c p.2 (r.2 + Finsupp.single i 1) ((N + 1) - j))) := by ring
        _ = (-1 : ℂ) ^ j *
              (fsKap odd r.1 (r.2 + Finsupp.single i 1) : ℂ) *
              ∑ t, b.repr (M a p.1 r.1 j) t *
                (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd (r.2 + Finsupp.single i 1)) *
                B (b t) (((r.2 i : ℂ) + 1) •
                  M c p.2 (r.2 + Finsupp.single i 1) ((N + 1) - j)) := by rw [hsum]
    rw [hlin, hindex, hQ]
    rw [fsCnt_add_single odd r.2 i]
    rw [fsKap_add_least_right odd i r.1 r.2 hmin_r1 hzero_r1]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hpull1 : (∑ t, b.repr (M a p.1 r.1 j) t *
          (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))) *
          B (b t) (∑ p' ∈ Finset.antidiagonal p.2,
            ∑ q' ∈ Finset.antidiagonal r.2,
              (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
                b.repr (P i c p'.1 q'.1) o • M o p'.2 q'.2 (N - j)))
        = ∑ p' ∈ Finset.antidiagonal p.2, ∑ t,
            b.repr (M a p.1 r.1 j) t *
              (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))) *
              B (b t) (∑ q' ∈ Finset.antidiagonal r.2,
                (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
                  b.repr (P i c p'.1 q'.1) o • M o p'.2 q'.2 (N - j)) := by
      simpa using repr_pairing_sum_smul_right (b := b) (B := B)
        (u := M a p.1 r.1 j)
        (w := fun t => (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))))
        (s := Finset.antidiagonal p.2) (c := fun _ : D × D => (1 : ℂ))
        (v := fun p' : D × D => ∑ q' ∈ Finset.antidiagonal r.2,
          (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
            b.repr (P i c p'.1 q'.1) o • M o p'.2 q'.2 (N - j))
    have hpull2 : ∀ p' : D × D,
        (∑ t, b.repr (M a p.1 r.1 j) t *
            (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))) *
            B (b t) (∑ q' ∈ Finset.antidiagonal r.2,
              (fsKap odd q'.1 q'.2 : ℂ) • ∑ o : I,
                b.repr (P i c p'.1 q'.1) o • M o p'.2 q'.2 (N - j)))
        = ∑ q' ∈ Finset.antidiagonal r.2,
            (fsKap odd q'.1 q'.2 : ℂ) *
              ∑ t, b.repr (M a p.1 r.1 j) t *
                (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))) *
                B (b t) (∑ o : I,
                  b.repr (P i c p'.1 q'.1) o • M o p'.2 q'.2 (N - j)) := by
      intro p'
      simpa using repr_pairing_sum_smul_right (b := b) (B := B)
        (u := M a p.1 r.1 j)
        (w := fun t => (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))))
        (s := Finset.antidiagonal r.2)
        (c := fun q' : (I →₀ ℕ) × (I →₀ ℕ) => (fsKap odd q'.1 q'.2 : ℂ))
        (v := fun q' : (I →₀ ℕ) × (I →₀ ℕ) => ∑ o : I,
          b.repr (P i c p'.1 q'.1) o • M o p'.2 q'.2 (N - j))
    have hpull3 : ∀ p' : D × D, ∀ q' : (I →₀ ℕ) × (I →₀ ℕ),
        (∑ t, b.repr (M a p.1 r.1 j) t *
            (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))) *
            B (b t) (∑ o : I,
              b.repr (P i c p'.1 q'.1) o • M o p'.2 q'.2 (N - j)))
        = ∑ o : I, b.repr (P i c p'.1 q'.1) o *
            ∑ t, b.repr (M a p.1 r.1 j) t *
              (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))) *
              B (b t) (M o p'.2 q'.2 (N - j)) := by
      intro p' q'
      simpa using repr_pairing_sum_smul_right (b := b) (B := B)
        (u := M a p.1 r.1 j)
        (w := fun t => (-1 : ℂ) ^ (fsPar (odd t) * (fsCnt odd r.2 + fsPar (odd i))))
        (s := Finset.univ)
        (c := fun o : I => b.repr (P i c p'.1 q'.1) o)
        (v := fun o : I => M o p'.2 q'.2 (N - j))
    rw [hpull1]
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p' hp'
    rw [hpull2 p']
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q' hq'
    rw [hpull3 p' q']
    have hqsum_r2 : q'.1 + q'.2 = r.2 :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hq'
    have hcnt_r2 : fsCnt odd r.2 = fsCnt odd q'.1 + fsCnt odd q'.2 := by
      rw [← hqsum_r2, fsCnt_add]
    rw [hcnt_r2]
    have hsq_r1q1 : ∀ k, odd k = true → r.1 k + q'.1 k ≤ 1 := by
      intro k hk
      have h1 := hsq1 k hk
      have h2 : m1 k = r.1 k + r.2 k := by rw [← hr_sum, Finsupp.add_apply]
      have h3 : q'.1 k ≤ r.2 k := by
        have hsumk : q'.1 k + q'.2 k = r.2 k := by
          have := congrArg (fun f : I →₀ ℕ => f k) hqsum_r2
          simpa [Finsupp.add_apply] using this
        rw [← hsumk]
        exact Nat.le_add_right _ _
      rw [h2] at h1
      exact le_trans (Nat.add_le_add_left h3 _) h1
    have hprod_split : (fsKap odd r.1 r.2 : ℂ) * (fsKap odd q'.1 q'.2 : ℂ) =
        (-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1) *
          ((fsKap odd q'.1 (r.1 + q'.2) : ℂ) * (fsKap odd r.1 q'.2 : ℂ)) := by
      have hz : fsKap odd r.1 r.2 * fsKap odd q'.1 q'.2 =
          (-1 : ℤ) ^ (fsCnt odd r.1 * fsCnt odd q'.1) *
            (fsKap odd q'.1 (r.1 + q'.2) * fsKap odd r.1 q'.2) := by
        rw [← hqsum_r2]
        exact fsKap_mul_split odd r.1 q'.1 q'.2 hsq_r1q1
      calc (fsKap odd r.1 r.2 : ℂ) * (fsKap odd q'.1 q'.2 : ℂ)
          = ((fsKap odd r.1 r.2 * fsKap odd q'.1 q'.2 : ℤ) : ℂ) := by
              push_cast
              ring
        _ = (((-1 : ℤ) ^ (fsCnt odd r.1 * fsCnt odd q'.1) *
              (fsKap odd q'.1 (r.1 + q'.2) * fsKap odd r.1 q'.2) : ℤ) : ℂ) := by
              rw [hz]
        _ = (-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1) *
              ((fsKap odd q'.1 (r.1 + q'.2) : ℂ) * (fsKap odd r.1 q'.2 : ℂ)) := by
              push_cast
              ring
    have hprod_rewrite : ∀ z : ℂ,
        ((-1 : ℂ) ^ j * ((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
            (fsKap odd r.1 r.2 : ℂ))) *
          ((fsKap odd q'.1 q'.2 : ℂ) * z)
        = (-1 : ℂ) ^ j * ((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
            ((-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1) *
              ((fsKap odd q'.1 (r.1 + q'.2) : ℂ) * (fsKap odd r.1 q'.2 : ℂ)))) * z := by
      intro z
      calc ((-1 : ℂ) ^ j * ((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
              (fsKap odd r.1 r.2 : ℂ))) *
            ((fsKap odd q'.1 q'.2 : ℂ) * z)
          = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1)) *
              ((fsKap odd r.1 r.2 : ℂ) * (fsKap odd q'.1 q'.2 : ℂ)) * z := by ring
        _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1)) *
              ((-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1) *
                ((fsKap odd q'.1 (r.1 + q'.2) : ℂ) * (fsKap odd r.1 q'.2 : ℂ))) * z := by
              rw [hprod_split]
        _ = (-1 : ℂ) ^ j * ((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
              ((-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1) *
                ((fsKap odd q'.1 (r.1 + q'.2) : ℂ) * (fsKap odd r.1 q'.2 : ℂ)))) * z := by
              ring
    have hST :
        ((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
          (-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1)) *
          (∑ o : I, b.repr (P i c p'.1 q'.1) o *
            ∑ t, b.repr (M a p.1 r.1 j) t *
              (-1 : ℂ) ^ (fsPar (odd t) * ((fsCnt odd q'.1 + fsCnt odd q'.2) + fsPar (odd i))) *
              B (b t) (M o p'.2 q'.2 (N - j)))
        = (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
          (∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd q'.1)) *
            b.repr (P i c p'.1 q'.1) o *
            ∑ t, b.repr (M a p.1 r.1 j) t *
              (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd q'.2) *
              B (b t) (M o p'.2 q'.2 (N - j))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro t _
      by_cases hrepr : b.repr (M a p.1 r.1 j) t = 0
      · simp [hrepr]
      · have hsig := sign_prod_eq_aux (fsPar (odd a)) (fsPar (odd i))
            (fsCnt odd r.1) (fsCnt odd q'.1) (fsCnt odd q'.2) (fsPar (odd t))
            (hMpar a p.1 r.1 j t hrepr)
        calc ((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
              (-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1)) *
              (b.repr (P i c p'.1 q'.1) o *
                (b.repr (M a p.1 r.1 j) t *
                  (-1 : ℂ) ^ (fsPar (odd t) *
                    ((fsCnt odd q'.1 + fsCnt odd q'.2) + fsPar (odd i))) *
                  B (b t) (M o p'.2 q'.2 (N - j))))
            = (b.repr (P i c p'.1 q'.1) o * b.repr (M a p.1 r.1 j) t *
                B (b t) (M o p'.2 q'.2 (N - j))) *
                (((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
                  (-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1)) *
                  (-1 : ℂ) ^ (fsPar (odd t) *
                    ((fsCnt odd q'.1 + fsCnt odd q'.2) + fsPar (odd i)))) := by ring
          _ = (b.repr (P i c p'.1 q'.1) o * b.repr (M a p.1 r.1 j) t *
                B (b t) (M o p'.2 q'.2 (N - j))) *
                (((-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
                  (-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd q'.1)) *
                  (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd q'.2)) := by rw [hsig]
          _ = (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
                (((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd q'.1)) *
                  b.repr (P i c p'.1 q'.1) o *
                  (b.repr (M a p.1 r.1 j) t *
                    (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd q'.2) *
                    B (b t) (M o p'.2 q'.2 (N - j)))) := by ring
    have hreassoc : ∀ z : ℂ,
        ((-1 : ℂ) ^ j * ((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
            ((-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1) *
              ((fsKap odd q'.1 (r.1 + q'.2) : ℂ) * (fsKap odd r.1 q'.2 : ℂ))))) * z
        = ((-1 : ℂ) ^ j *
            ((fsKap odd q'.1 (r.1 + q'.2) : ℂ) * (fsKap odd r.1 q'.2 : ℂ))) *
          (((-1 : ℂ) ^ (fsPar (odd i) * fsCnt odd r.1) *
            (-1 : ℂ) ^ (fsCnt odd r.1 * fsCnt odd q'.1)) * z) := by
      intro z
      ring
    rw [hprod_rewrite, hreassoc, hST]
    dsimp only [Term2]
    ring
  have hTerm2_eq : ∀ u1 e1 e2 v1 s1 s2 j',
      Term2 u1 e1 e2 v1 s1 s2 j' =
        (fsKap odd v1 (s1 + s2) : ℂ) *
          ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v1)) *
            b.repr (P i c u1 v1) o * Body2 o e1 e2 s1 s2 j' := by
    intro u1 e1 e2 v1 s1 s2 j'
    dsimp only [Term2, Body2]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    apply Finset.sum_congr rfl
    intro x _
    rw [show (if odd x = true then (1 : ℕ) else 0) * fsCnt odd s2 =
        fsCnt odd s2 * (if odd x = true then (1 : ℕ) else 0) from Nat.mul_comm _ _]
    ring
  have hstep2 :
      (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
        ∑ j ∈ Finset.range (N + 1), ∑ p' ∈ Finset.antidiagonal p.2,
          ∑ q' ∈ Finset.antidiagonal r.2,
            Term2 p'.1 p.1 p'.2 q'.1 r.1 q'.2 j)
      = ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
          ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
            ∑ j' ∈ Finset.range (N + 1),
              Term2 u.1 e.1 e.2 v.1 s.1 s.2 j' := by
    calc
      (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
        ∑ j ∈ Finset.range (N + 1), ∑ p' ∈ Finset.antidiagonal p.2,
          ∑ q' ∈ Finset.antidiagonal r.2,
            Term2 p'.1 p.1 p'.2 q'.1 r.1 q'.2 j)
        = ∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
            ∑ p' ∈ Finset.antidiagonal p.2, ∑ j ∈ Finset.range (N + 1),
              ∑ q' ∈ Finset.antidiagonal r.2,
                Term2 p'.1 p.1 p'.2 q'.1 r.1 q'.2 j := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_comm]
        _ = ∑ p ∈ Finset.antidiagonal d, ∑ p' ∈ Finset.antidiagonal p.2,
            ∑ r ∈ Finset.antidiagonal m1, ∑ j ∈ Finset.range (N + 1),
              ∑ q' ∈ Finset.antidiagonal r.2,
                Term2 p'.1 p.1 p'.2 q'.1 r.1 q'.2 j := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_comm]
        _ = ∑ p ∈ Finset.antidiagonal d, ∑ p' ∈ Finset.antidiagonal p.2,
            ∑ r ∈ Finset.antidiagonal m1, ∑ q' ∈ Finset.antidiagonal r.2,
              ∑ j ∈ Finset.range (N + 1),
                Term2 p'.1 p.1 p'.2 q'.1 r.1 q'.2 j := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro p' hp'
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_comm]
        _ = ∑ u ∈ Finset.antidiagonal d, ∑ e ∈ Finset.antidiagonal u.2,
            ∑ r ∈ Finset.antidiagonal m1, ∑ q' ∈ Finset.antidiagonal r.2,
              ∑ j ∈ Finset.range (N + 1),
                Term2 u.1 e.1 e.2 q'.1 r.1 q'.2 j := by
            exact sum_antidiagonal_triple_right d (fun a b c =>
              ∑ r ∈ Finset.antidiagonal m1, ∑ q' ∈ Finset.antidiagonal r.2,
                ∑ j ∈ Finset.range (N + 1),
                  Term2 b a c q'.1 r.1 q'.2 j)
        _ = ∑ u ∈ Finset.antidiagonal d, ∑ e ∈ Finset.antidiagonal u.2,
            ∑ v ∈ Finset.antidiagonal m1, ∑ s ∈ Finset.antidiagonal v.2,
              ∑ j ∈ Finset.range (N + 1),
                Term2 u.1 e.1 e.2 v.1 s.1 s.2 j := by
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro e he
            exact sum_antidiagonal_triple_right m1 (fun a b c =>
              ∑ j ∈ Finset.range (N + 1),
                Term2 u.1 e.1 e.2 b a c j)
        _ = ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
            ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
              ∑ j ∈ Finset.range (N + 1),
                Term2 u.1 e.1 e.2 v.1 s.1 s.2 j := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [Finset.sum_comm]
  have hbridge :
      (∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
          ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
            ∑ j' ∈ Finset.range (N + 1),
              Term2 u.1 e.1 e.2 v.1 s.1 s.2 j')
      = ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
          (fsKap odd v.1 v.2 : ℂ) *
            ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
              b.repr (P i c u.1 v.1) o * fsUnit b odd B M N a o u.2 v.2 := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    have hfs : ∀ o : I, fsUnit b odd B M N a o u.2 v.2 =
        ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
          ∑ j' ∈ Finset.range (N + 1),
            Body2 o e.1 e.2 s.1 s.2 j' := by
      intro o
      dsimp only [Body2]
    symm
    calc
      (fsKap odd v.1 v.2 : ℂ) *
          ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
            b.repr (P i c u.1 v.1) o * fsUnit b odd B M N a o u.2 v.2
        = ∑ o : I, (fsKap odd v.1 v.2 : ℂ) *
            (((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
              b.repr (P i c u.1 v.1) o *
              ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
                ∑ j' ∈ Finset.range (N + 1),
                  Body2 o e.1 e.2 s.1 s.2 j') := by
            rw [Finset.mul_sum]
        _ = ∑ o : I, ∑ e ∈ Finset.antidiagonal u.2,
              ∑ s ∈ Finset.antidiagonal v.2,
                ∑ j' ∈ Finset.range (N + 1),
                  (fsKap odd v.1 v.2 : ℂ) *
                    (((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
                      b.repr (P i c u.1 v.1) o *
                      Body2 o e.1 e.2 s.1 s.2 j') := by
            apply Finset.sum_congr rfl
            intro o _
            simp only [Finset.mul_sum]
        _ = ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
              ∑ j' ∈ Finset.range (N + 1), ∑ o : I,
                (fsKap odd v.1 v.2 : ℂ) *
                  (((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
                    b.repr (P i c u.1 v.1) o *
                    Body2 o e.1 e.2 s.1 s.2 j') := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro e he
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s hs
            rw [Finset.sum_comm]
        _ = ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
              ∑ j' ∈ Finset.range (N + 1),
                Term2 u.1 e.1 e.2 v.1 s.1 s.2 j' := by
            apply Finset.sum_congr rfl
            intro e he
            apply Finset.sum_congr rfl
            intro s hs
            apply Finset.sum_congr rfl
            intro j' hj'
            rw [hTerm2_eq]
            have hs_sum : s.1 + s.2 = v.2 :=
              Finset.HasAntidiagonal.mem_antidiagonal.mp hs
            rw [hs_sum]
            rw [Finset.mul_sum]
  calc (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
      (((r.2 i : ℂ) + 1) * ∑ j ∈ Finset.range (N + 2), T p r j))
      = ∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
          ∑ j ∈ Finset.range (N + 1), (((r.2 i : ℂ) + 1) * T p r j) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro r hr
          exact hstep1 p hp r hr
    _ = ∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
          ∑ j ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
              ∑ p' ∈ Finset.antidiagonal p.2, ∑ q' ∈ Finset.antidiagonal r.2,
                Term2 p'.1 p.1 p'.2 q'.1 r.1 q'.2 j := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro j hj
          exact hterm p hp r hr j hj
    _ = (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
          (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
            ∑ j ∈ Finset.range (N + 1), ∑ p' ∈ Finset.antidiagonal p.2,
              ∑ q' ∈ Finset.antidiagonal r.2,
                Term2 p'.1 p.1 p'.2 q'.1 r.1 q'.2 j) := by
          simp only [Finset.mul_sum]
    _ = (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
          (∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
            ∑ e ∈ Finset.antidiagonal u.2, ∑ s ∈ Finset.antidiagonal v.2,
              ∑ j' ∈ Finset.range (N + 1),
                Term2 u.1 e.1 e.2 v.1 s.1 s.2 j') := by
          rw [hstep2]
    _ = (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
          (∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
            (fsKap odd v.1 v.2 : ℂ) *
              ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
                b.repr (P i c u.1 v.1) o * fsUnit b odd B M N a o u.2 v.2) := by
          rw [hbridge]
    _ = (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
          ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
            (fsKap odd v.1 v.2 : ℂ) *
              ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
                b.repr (P i c u.1 v.1) o * fsUnit b odd B M N a o u.2 v.2 := by
          simp only [Finset.mul_sum]

/-- The bulk step of ordinary unitarity: adding a nonzero bulk monomial to the loop
power vanishes the unitarity sum. -/
theorem fsUnit_bulk_step
    {I D H : Type*} [LinearOrder I] [AddCommMonoid D] [Finset.HasAntidiagonal D]
    [DecidableEq D] [AddCommGroup H] [Module ℂ H] [Fintype I]
    (b : Module.Basis I ℂ H) (odd : I → Bool) (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (M : I → D → (I →₀ ℕ) → ℕ → H) (P : I → I → D → (I →₀ ℕ) → H)
    (hM0 : ∀ a d m, M a d m 0 = if d = 0 ∧ m = 0 then b a else 0)
    (hMpar : ∀ a d m j t, b.repr (M a d m j) t ≠ 0 →
      (fsPar (odd a) + fsCnt odd m + fsPar (odd t)) % 2 = 0)
    (hQDE : ∀ i a d m j, (∀ k ∈ m.support, i ≤ k) →
      (∀ k, odd k = true → m k + Finsupp.single i 1 k ≤ 1) →
      ((m i : ℂ) + 1) • M a d (m + Finsupp.single i 1) (j + 1) =
        ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal m,
          (fsKap odd q.1 q.2 : ℂ) • ∑ o : I, b.repr (P i a p.1 q.1) o • M o p.2 q.2 j)
    (hFrob : ∀ i a c d m, (∀ k, odd k = true → m k ≤ 1) →
      B (P i a d m) (b c) =
        (-1 : ℂ) ^ (fsPar (odd a) * (fsPar (odd i) + fsCnt odd m)) * B (b a) (P i c d m))
    (N : ℕ)
    (hN : ∀ a c d m, (∀ k, odd k = true → m k ≤ 1) →
      fsUnit b odd B M N a c d m = if N = 0 ∧ d = 0 ∧ m = 0 then B (b a) (b c) else 0)
    (a c : I) (d : D) (m : I →₀ ℕ) (hm : ∀ k, odd k = true → m k ≤ 1) (hne : m ≠ 0) :
    fsUnit b odd B M (N + 1) a c d m = 0 := by
  classical
  have hsupp : m.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hne
    ext k
    have hk : k ∉ m.support := by rw [h]; simp
    by_contra hk0
    exact hk (Finsupp.mem_support_iff.mpr hk0)
  let i : I := m.support.min' hsupp
  let m1 : I →₀ ℕ := m - Finsupp.single i 1
  have hi_mem : i ∈ m.support := Finset.min'_mem _ _
  have hmin_supp : ∀ k ∈ m.support, i ≤ k := fun k hk => Finset.min'_le m.support k hk
  have hmi_ne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi_mem
  have hpos_i : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmi_ne)
  have hm_eq : m1 + Finsupp.single i 1 = m := by
    ext k
    dsimp only [m1]
    by_cases hki : k = i
    · rw [hki, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      exact Nat.sub_add_cancel hpos_i
    · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hki,
        Nat.sub_zero, add_zero]
  have hm1_le_m : ∀ k, m1 k ≤ m k := by
    intro k
    rw [← hm_eq, Finsupp.add_apply]
    exact Nat.le_add_right _ _
  have hm1_min : ∀ k ∈ m1.support, i ≤ k := by
    intro k hk
    apply hmin_supp k
    have hkne : m1 k ≠ 0 := Finsupp.mem_support_iff.mp hk
    exact Finsupp.mem_support_iff.mpr
      (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hkne) (hm1_le_m k)))
  have hsq1 : ∀ k, odd k = true → m1 k ≤ 1 := fun k hk => le_trans (hm1_le_m k) (hm k hk)
  have hval_i : m1 i + 1 = m i := by
    have := congrArg (fun f : I →₀ ℕ => f i) hm_eq
    simpa [Finsupp.add_apply, Finsupp.single_eq_same] using this
  have hi1 : odd i = true → m1 i = 0 := by
    intro hk
    have hmile : m i ≤ 1 := hm i hk
    omega
  have hfac : ((m1 i : ℂ) + 1) ≠ 0 := by
    have hcast : ((m1 i : ℂ) + 1) = ((m1 i + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [hcast, hval_i]
    exact Nat.cast_ne_zero.mpr hmi_ne
  let Fp : (D × D) → (I →₀ ℕ) → (I →₀ ℕ) → ℂ :=
    fun p q1 q2 =>
      ∑ j ∈ Finset.range (N + 2),
        (-1 : ℂ) ^ j * (fsKap odd q1 q2 : ℂ) *
          ∑ t, b.repr (M a p.1 q1 j) t *
            (-1 : ℂ) ^ (fsPar (odd t) * fsCnt odd q2) *
            B (b t) (M c p.2 q2 ((N + 1) - j))
  let A1 : (D × D) → ((I →₀ ℕ) × (I →₀ ℕ)) → ℂ :=
    fun p r => ((r.1 i : ℂ) + 1) * Fp p (r.1 + Finsupp.single i 1) r.2
  let A2 : (D × D) → ((I →₀ ℕ) × (I →₀ ℕ)) → ℂ :=
    fun p r => ((r.2 i : ℂ) + 1) * Fp p r.1 (r.2 + Finsupp.single i 1)
  have hsplit : ((m1 i : ℂ) + 1) * fsUnit b odd B M (N + 1) a c d m =
      (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1, A1 p r) +
        (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1, A2 p r) := by
    calc ((m1 i : ℂ) + 1) * fsUnit b odd B M (N + 1) a c d m
        = ((m1 i : ℂ) + 1) *
            fsUnit b odd B M (N + 1) a c d (m1 + Finsupp.single i 1) := by
            rw [← hm_eq]
      _ = ∑ p ∈ Finset.antidiagonal d,
            ∑ q ∈ Finset.antidiagonal (m1 + Finsupp.single i 1),
              (((m1 i : ℂ) + 1) * Fp p q.1 q.2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.mul_sum]
      _ = ∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1,
            (A1 p r + A2 p r) := by
            apply Finset.sum_congr rfl
            intro p hp
            have h' : (∑ q ∈ Finset.antidiagonal (m1 + Finsupp.single i 1),
                (((m1 i : ℂ) + 1) * Fp p q.1 q.2)) =
                ((m1 i : ℂ) + 1) *
                  ∑ q ∈ Finset.antidiagonal (m1 + Finsupp.single i 1),
                    Fp p q.1 q.2 := by
              rw [Finset.mul_sum]
            rw [h']
            rw [antidiagonal_single_leibniz m1 i (fun q1 q2 => Fp p q1 q2)]
      _ = (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1, A1 p r) +
            (∑ p ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal m1, A2 p r) := by
            simp only [Finset.sum_add_distrib]
  let A : ℂ := ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
      (fsKap odd v.1 v.2 : ℂ) *
        ∑ o : I, b.repr (P i a u.1 v.1) o * fsUnit b odd B M N o c u.2 v.2
  let Bsum : ℂ := ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
      (fsKap odd v.1 v.2 : ℂ) *
        ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
          b.repr (P i c u.1 v.1) o * fsUnit b odd B M N a o u.2 v.2
  have hmul : ((m1 i : ℂ) + 1) * fsUnit b odd B M (N + 1) a c d m =
      - A + (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) * Bsum := by
    have hf : (∑ p ∈ Finset.antidiagonal d,
          ∑ r ∈ Finset.antidiagonal m1, A1 p r) =
        - ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
          (fsKap odd v.1 v.2 : ℂ) *
            ∑ o : I, b.repr (P i a u.1 v.1) o * fsUnit b odd B M N o c u.2 v.2 := by
      simpa only [A1, Fp] using
        (fsUnit_bulk_first_half (b := b) (odd := odd) (B := B) (M := M) (P := P)
          hM0 hQDE N a c d m1 i hm1_min hsq1 hi1)
    have hs : (∑ p ∈ Finset.antidiagonal d,
          ∑ r ∈ Finset.antidiagonal m1, A2 p r) =
        (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
          ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m1,
            (fsKap odd v.1 v.2 : ℂ) *
              ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
                b.repr (P i c u.1 v.1) o * fsUnit b odd B M N a o u.2 v.2 := by
      simpa only [A2, Fp] using
        (fsUnit_bulk_second_half (b := b) (odd := odd) (B := B) (M := M) (P := P)
          hM0 hMpar hQDE N a c d m1 i hm1_min hsq1 hi1)
    rw [hsplit, hf, hs]
  have hsq_v2 : ∀ v ∈ Finset.antidiagonal m1,
      ∀ k, odd k = true → v.2 k ≤ 1 := by
    intro v hv k hk
    have hvsum : v.1 + v.2 = m1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    have hle : v.2 k ≤ m1 k := by
      rw [← hvsum, Finsupp.add_apply]
      exact Nat.le_add_left _ _
    exact le_trans hle (hsq1 k hk)
  by_cases hNz : N = 0
  · subst N
    have hAval : A = ∑ u ∈ Finset.antidiagonal d,
        ∑ v ∈ Finset.antidiagonal m1, (fsKap odd v.1 v.2 : ℂ) *
          ∑ o : I, b.repr (P i a u.1 v.1) o *
            (if u.2 = 0 ∧ v.2 = 0 then B (b o) (b c) else 0) := by
      dsimp only [A]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      rw [hN o c u.2 v.2 (hsq_v2 v hv)]
      simp
    have huniq_u : ∀ u ∈ Finset.antidiagonal d, u.2 = 0 → u = (d, 0) := by
      intro u hu h2
      have hu1 : u.1 = d := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
        rw [h2, add_zero] at this
        exact this
      exact Prod.ext hu1 h2
    have huniq_v : ∀ v ∈ Finset.antidiagonal m1, v.2 = 0 → v = (m1, 0) := by
      intro v hv h2
      have hv1 : v.1 = m1 := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
        rw [h2, add_zero] at this
        exact this
      exact Prod.ext hv1 h2
    have hA_collapse : A = ∑ o : I, b.repr (P i a d m1) o * B (b o) (b c) := by
      rw [hAval]
      have hsum_u : (∑ u ∈ Finset.antidiagonal d,
            ∑ v ∈ Finset.antidiagonal m1, (fsKap odd v.1 v.2 : ℂ) *
              ∑ o : I, b.repr (P i a u.1 v.1) o *
                (if u.2 = 0 ∧ v.2 = 0 then B (b o) (b c) else 0)) =
          ∑ v ∈ Finset.antidiagonal m1, (fsKap odd v.1 v.2 : ℂ) *
              ∑ o : I, b.repr (P i a d v.1) o *
                (if (0 : D) = 0 ∧ v.2 = 0 then B (b o) (b c) else 0) := by
        apply Finset.sum_eq_single (d, 0)
        · intro u hu hne
          have hu2 : u.2 ≠ 0 := by
            intro h2
            exact hne (huniq_u u hu h2)
          simp [hu2]
        · intro hnot
          exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d))).elim
      rw [hsum_u]
      have hsum_v : (∑ v ∈ Finset.antidiagonal m1, (fsKap odd v.1 v.2 : ℂ) *
            ∑ o : I, b.repr (P i a d v.1) o *
              (if (0 : D) = 0 ∧ v.2 = 0 then B (b o) (b c) else 0)) =
          (fsKap odd m1 0 : ℂ) * ∑ o : I, b.repr (P i a d m1) o *
            (if (0 : D) = 0 ∧ (0 : I →₀ ℕ) = 0 then B (b o) (b c) else 0) := by
        apply Finset.sum_eq_single (m1, 0)
        · intro v hv hne
          have hv2 : v.2 ≠ 0 := by
            intro h2
            exact hne (huniq_v v hv h2)
          simp [hv2]
        · intro hnot
          exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m1))).elim
      rw [hsum_v]
      simp [fsKap_zero_right]
    have hA0 : A = B (P i a d m1) (b c) := by
      rw [hA_collapse]
      exact pairing_sum_repr_left b B (P i a d m1) (b c)
    have hBval : Bsum = ∑ u ∈ Finset.antidiagonal d,
        ∑ v ∈ Finset.antidiagonal m1, (fsKap odd v.1 v.2 : ℂ) *
          ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
            b.repr (P i c u.1 v.1) o *
            (if u.2 = 0 ∧ v.2 = 0 then B (b a) (b o) else 0) := by
      dsimp only [Bsum]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      rw [hN a o u.2 v.2 (hsq_v2 v hv)]
      simp
    have hB_collapse : Bsum =
        ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd m1)) *
          ∑ o : I, b.repr (P i c d m1) o * B (b a) (b o) := by
      rw [hBval]
      have hsum_u : (∑ u ∈ Finset.antidiagonal d,
            ∑ v ∈ Finset.antidiagonal m1, (fsKap odd v.1 v.2 : ℂ) *
              ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
                b.repr (P i c u.1 v.1) o *
                (if u.2 = 0 ∧ v.2 = 0 then B (b a) (b o) else 0)) =
          ∑ v ∈ Finset.antidiagonal m1, (fsKap odd v.1 v.2 : ℂ) *
              ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
                b.repr (P i c d v.1) o *
                (if (0 : D) = 0 ∧ v.2 = 0 then B (b a) (b o) else 0) := by
        apply Finset.sum_eq_single (d, 0)
        · intro u hu hne
          have hu2 : u.2 ≠ 0 := by
            intro h2
            exact hne (huniq_u u hu h2)
          simp [hu2]
        · intro hnot
          exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d))).elim
      rw [hsum_u]
      have hsum_v : (∑ v ∈ Finset.antidiagonal m1, (fsKap odd v.1 v.2 : ℂ) *
            ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
              b.repr (P i c d v.1) o *
              (if (0 : D) = 0 ∧ v.2 = 0 then B (b a) (b o) else 0)) =
          (fsKap odd m1 0 : ℂ) *
            ∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd m1)) *
              b.repr (P i c d m1) o *
              (if (0 : D) = 0 ∧ (0 : I →₀ ℕ) = 0 then B (b a) (b o) else 0) := by
        apply Finset.sum_eq_single (m1, 0)
        · intro v hv hne
          have hv2 : v.2 ≠ 0 := by
            intro h2
            exact hne (huniq_v v hv h2)
          simp [hv2]
        · intro hnot
          exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m1))).elim
      rw [hsum_v]
      rw [fsKap_zero_right odd m1]
      simp only [Int.cast_one, one_mul, true_and, ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring
    have hB0 : Bsum = ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd m1)) *
        B (b a) (P i c d m1) := by
      rw [hB_collapse]
      rw [pairing_sum_repr_right b B (b a) (P i c d m1)]
    have hcoef : (-1 : ℂ) ^ (fsPar (odd i) * fsPar (odd a)) *
        ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd m1)) =
        (-1 : ℂ) ^ (fsPar (odd a) * (fsPar (odd i) + fsCnt odd m1)) := by
      rw [← pow_add]
      congr 1
      ring
    have hmul0 : ((m1 i : ℂ) + 1) * fsUnit b odd B M 1 a c d m = 0 := by
      rw [hmul, hA0, hB0, ← mul_assoc, hcoef, ← hFrob i a c d m1 hsq1]
      ring
    exact (mul_eq_zero.mp hmul0).resolve_left hfac
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hNz
    have hU0 : ∀ (o c' : I) (e : D) (s : I →₀ ℕ),
        (∀ k, odd k = true → s k ≤ 1) →
          fsUnit b odd B M N o c' e s = 0 := by
      intro o c' e s hs
      rw [hN o c' e s hs, if_neg]
      intro hcon
      exact hNz hcon.1
    have hA0 : A = 0 := by
      dsimp only [A]
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      have hinner : (∑ o : I, b.repr (P i a u.1 v.1) o *
          fsUnit b odd B M N o c u.2 v.2) = 0 := by
        apply Finset.sum_eq_zero
        intro o _
        rw [hU0 o c u.2 v.2 (hsq_v2 v hv)]
        ring
      rw [hinner, mul_zero]
    have hB0 : Bsum = 0 := by
      dsimp only [Bsum]
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      have hinner : (∑ o : I, ((-1 : ℂ) ^ (fsPar (odd a) * fsCnt odd v.1)) *
          b.repr (P i c u.1 v.1) o * fsUnit b odd B M N a o u.2 v.2) = 0 := by
        apply Finset.sum_eq_zero
        intro o _
        rw [hU0 a o u.2 v.2 (hsq_v2 v hv)]
        ring
      rw [hinner, mul_zero]
    have hmul0 : ((m1 i : ℂ) + 1) * fsUnit b odd B M (N + 1) a c d m = 0 := by
      rw [hmul, hA0, hB0]
      ring
    exact (mul_eq_zero.mp hmul0).resolve_left hfac

end HodgeAtoms

