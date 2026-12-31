module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.twist_series
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical DirectSum

namespace HodgeAtoms

/-- The coordinate of a homogeneous basis vector of degree `n`, as an element of the `n`-th
component. -/
theorem component_of_repr {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
    {I : Type*} {b : Module.Basis I ℂ (DirectSum ℕ W)} {e : I → ℕ}
    (i : I) (a : W (e i)) (ha : b i = DirectSum.of W (e i) a) (n : ℕ) (h : e i = n) :
    DirectSum.component ℂ ℕ W n (b i) = h ▸ a := by
  cases h
  show (b i) (e i) = a
  rw [ha]
  exact DirectSum.of_eq_same (e i) a

/-- Applying the degree-`n` inclusion to the degree-`n` component of a homogeneous basis vector
recovers it. -/
theorem of_component {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
    {I : Type*} {b : Module.Basis I ℂ (DirectSum ℕ W)} {e : I → ℕ}
    (i : I) (a : W (e i)) (ha : b i = DirectSum.of W (e i) a) (n : ℕ) (h : e i = n) :
    DirectSum.of W n (DirectSum.component ℂ ℕ W n (b i)) = b i := by
  rw [component_of_repr i a ha n h]
  cases h
  show DirectSum.of W (e i) a = b i
  exact ha.symm

/-- The coordinate of a homogeneous basis vector at a different degree vanishes. -/
theorem component_of_repr_ne {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
    {I : Type*} {b : Module.Basis I ℂ (DirectSum ℕ W)} {e : I → ℕ}
    (i : I) (a : W (e i)) (ha : b i = DirectSum.of W (e i) a) (n : ℕ) (h : e i ≠ n) :
    DirectSum.component ℂ ℕ W n (b i) = 0 := by
  show (b i) n = 0
  rw [ha]
  exact DirectSum.of_eq_of_ne (e i) n a h.symm

/-- The `n`-th component of a vector, in terms of the basis coordinates of its homogeneous
degree-`n` letters. -/
theorem component_eq_sum_filter {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
    {I : Type*} [Fintype I] {b : Module.Basis I ℂ (DirectSum ℕ W)} {e : I → ℕ}
    (hb : ∀ i, ∃ a, b i = DirectSum.of W (e i) a) (x : DirectSum ℕ W) (n : ℕ) :
    DirectSum.component ℂ ℕ W n x =
      ∑ i ∈ Finset.univ.filter (fun i => e i = n),
        b.repr x i • DirectSum.component ℂ ℕ W n (b i) := by
  have hx2 : DirectSum.component ℂ ℕ W n x =
      ∑ i ∈ Finset.univ, b.repr x i • DirectSum.component ℂ ℕ W n (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hx2]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi2 => ?_
  have hci : e i ≠ n := fun h => hi2 (Finset.mem_filter.mpr ⟨hi, h⟩)
  obtain ⟨a, ha⟩ := hb i
  rw [component_of_repr_ne i a ha n hci, smul_zero]

/-- If the coordinate of a cohomology class at a homogeneous basis letter of degree `2` is
nonzero, then its degree-`2` component is nonzero. -/
theorem component_two_ne_zero_of_repr_ne_zero {W : ℕ → Type*} [∀ n, AddCommGroup (W n)]
    [∀ n, Module ℂ (W n)] {I : Type*} [Fintype I] {b : Module.Basis I ℂ (DirectSum ℕ W)}
    {e : I → ℕ} (hb : ∀ i, ∃ a, b i = DirectSum.of W (e i) a) {r : I} (hr : e r = 2)
    (x : DirectSum ℕ W) (hx : b.repr x r ≠ 0) :
    DirectSum.component ℂ ℕ W 2 x ≠ 0 := by
  intro h0
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => e i = 2),
      b.repr x i • DirectSum.component ℂ ℕ W 2 (b i) = 0 := by
    rw [← component_eq_sum_filter hb x 2, h0]
  -- apply `of W 2` to get a vanishing sum of basis letters
  have hSzero : ∑ i ∈ Finset.univ.filter (fun i => e i = 2), b.repr x i • b i = 0 := by
    have h1 : DirectSum.of W 2 (∑ i ∈ Finset.univ.filter (fun i => e i = 2),
        b.repr x i • DirectSum.component ℂ ℕ W 2 (b i)) = 0 := by
      rw [hsum, map_zero]
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hei : e i = 2 := (Finset.mem_filter.mp hi).2
    obtain ⟨a, ha⟩ := hb i
    rw [DirectSum.of_smul, of_component i a ha 2 hei]
  -- enlarge the sum over the filter to a sum over all of `univ`, whose coefficients vanish by
  -- linear independence of the basis
  have g0 : ∀ i ∈ Finset.univ, i ∉ Finset.univ.filter (fun i => e i = 2) →
      (if e i = 2 then b.repr x i else 0) • b i = 0 := by
    intro i _ hi
    rw [ite_eq_right fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩), zero_smul]
  have heq : ∑ i ∈ Finset.univ.filter (fun i => e i = 2),
      (if e i = 2 then b.repr x i else 0) • b i =
        ∑ i ∈ Finset.univ.filter (fun i => e i = 2), b.repr x i • b i :=
    Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.mp hi).2]
  have hall : ∑ i ∈ Finset.univ, (if e i = 2 then b.repr x i else 0) • b i = 0 := by
    rw [← Finset.sum_subset (Finset.filter_subset _ _) g0, heq, hSzero]
  have hcoeff : ∀ i, (if e i = 2 then b.repr x i else 0) = 0 :=
    Fintype.linearIndependent_iff.mp b.linearIndependent _ hall
  exact hx (by simpa [hr] using hcoeff r)



/-- Under the parity hypothesis on the family, a nonzero basis coordinate at a homogeneous
degree-`2` letter forces the odd exponent sum to be even. -/
theorem bulkOddExp_even_of_repr_ne_zero
    {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
    {I : Type*} [Fintype I] {b : Module.Basis I ℂ (DirectSum ℕ W)} {e : I → ℕ}
    (hb : ∀ i, ∃ a, b i = DirectSum.of W (e i) a) {r : I} (hr : e r = 2)
    {L : Type*} [AddCommGroup L] {J : Type*} [LinearOrder J] (θ : J → ℤ)
    (τ : L → (J →₀ ℕ) → DirectSum ℕ W)
    (hpar : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j e' => (e' : ℤ) * θ j)))
    (l : L) (m : J →₀ ℕ) (hx : b.repr (τ l m) r ≠ 0) :
    Even (bulkOddExp θ m) := by
  have h2 : DirectSum.component ℂ ℕ W 2 (τ l m) ≠ 0 :=
    component_two_ne_zero_of_repr_ne_zero hb hr (τ l m) hx
  have hnotOdd : ¬ Odd (m.sum fun j e' => (e' : ℤ) * θ j) := by
    intro hs
    have h2' := (hpar l m 2 h2).mpr hs
    exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ h2'
  have hEven : Even (m.sum fun j e' => (e' : ℤ) * θ j) := Int.not_odd_iff_even.mp hnotOdd
  have hcast : ((m.sum fun j e' => (e' : ℤ) * θ j : ℤ) : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := hEven
    rw [show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) from rfl, ZMod.intCast_eq_intCast_iff,
      Int.modEq_zero_iff_dvd]
    exact ⟨k, by rw [hk]; ring⟩
  have hcast' : ((bulkOddExp θ m : ℕ) : ZMod 2) = 0 := by
    rw [← bulkOddExp_cast_zmod2 θ m]
    exact hcast
  rw [show (0 : ZMod 2) = ((0 : ℕ) : ZMod 2) from rfl, ZMod.natCast_eq_natCast_iff,
    Nat.modEq_zero_iff_dvd] at hcast'
  exact even_iff_two_dvd.mpr hcast'

/-- The sum of the two cross exponents of two monomials with an odd-squarefree sum and an even
odd exponent sum on the second factor is even. -/
theorem even_bulkCrossExp_add_of_good
    {J : Type*} [LinearOrder J] (θ : J → ℤ) {a b : J →₀ ℕ} {s : J →₀ ℕ}
    (hab : a + b = s) (hsq : ∀ j, Odd (θ j) → s j ≤ 1) (hvb : Even (bulkOddExp θ b)) :
    Even (bulkCrossExp θ a b + bulkCrossExp θ b a) := by
  have hzero : a.sum (fun j n => if Odd (θ j) then n * b j else 0) = 0 := by
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Odd (θ j)
    · rw [ite_eq_left hj]
      by_cases ha : a j = 0
      · simp [ha]
      · have h1 : 1 ≤ a j := Nat.one_le_iff_ne_zero.mpr ha
        have hs : a j + b j = s j := by
          have h := congrArg (fun f : J →₀ ℕ => f j) hab
          simpa only [Finsupp.add_apply] using h
        have hs2 := hsq j hj
        have hb0 : b j = 0 := by omega
        rw [hb0, mul_zero]
    · rw [ite_eq_right hj]
  have hsum0 : ((a.sum fun j n => if Odd (θ j) then n * b j else 0 : ℕ) : ZMod 2) = 0 := by
    rw [hzero, Nat.cast_zero]
  have hb0 : ((bulkOddExp θ b : ℕ) : ZMod 2) = 0 := by
    rw [show (0 : ZMod 2) = ((0 : ℕ) : ZMod 2) from rfl, ZMod.natCast_eq_natCast_iff,
      Nat.modEq_zero_iff_dvd]
    exact even_iff_two_dvd.mp hvb
  have hcast := bulkCrossExp_cast_add θ a b
  have hsum : ((bulkCrossExp θ a b + bulkCrossExp θ b a : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_add, hcast, hb0, hsum0]
    simp
  rw [show (0 : ZMod 2) = ((0 : ℕ) : ZMod 2) from rfl, ZMod.natCast_eq_natCast_iff,
    Nat.modEq_zero_iff_dvd] at hsum
  exact even_iff_two_dvd.mpr hsum

/-- The family series of the basis coordinate of a homogeneous degree-`2` letter commutes with
the family series of any other basis coordinate, under the parity hypothesis on the family. -/
theorem twistSeries_familyTwist_commute_of_degree_two_letter
    {L : Type*} [AddCommGroup L] {J : Type*} [LinearOrder J]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
    {I : Type*} [Fintype I] {b : Module.Basis I ℂ (DirectSum ℕ W)} {e : I → ℕ}
    (hb : ∀ i, ∃ a, b i = DirectSum.of W (e i) a) {r : I} (hr : e r = 2)
    (τ : L → (J →₀ ℕ) → DirectSum ℕ W)
    (hpar : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j e' => (e' : ℤ) * θ j))) (i : I) :
    (TwistSeries.ofFun (familyTwist θ A hAfinite) (fun g => b.repr (τ g.1 g.2) i)) *
        (TwistSeries.ofFun (familyTwist θ A hAfinite) (fun g => b.repr (τ g.1 g.2) r)) =
      (TwistSeries.ofFun (familyTwist θ A hAfinite) (fun g => b.repr (τ g.1 g.2) r)) *
        (TwistSeries.ofFun (familyTwist θ A hAfinite) (fun g => b.repr (τ g.1 g.2) i)) := by
  set T := familyTwist θ A hAfinite
  set Xi := TwistSeries.ofFun T fun g => b.repr (τ g.1 g.2) i
  set Xr := TwistSeries.ofFun T fun g => b.repr (τ g.1 g.2) r
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  have hswap : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), p ∈ T.anti s ↔ (p.2, p.1) ∈ T.anti s := by
    intro p
    rw [T.mem_anti, T.mem_anti]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, add_comm p.1 p.2 ▸ h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, add_comm p.2 p.1 ▸ h3⟩
  have himg : Finset.image Prod.swap (T.anti s) = T.anti s := by
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hswap q).mp hq
    · intro hp
      exact ⟨Prod.swap p, (hswap p).mp hp, Prod.swap_swap p⟩
  have hterm : ∀ p ∈ T.anti s,
      T.sgn p.2 p.1 * (Xr.coeff p.2) * (Xi.coeff p.1) =
        T.sgn p.1 p.2 * (Xi.coeff p.1) * (Xr.coeff p.2) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hp
    have hg' : T.good (p.1 + p.2) :=
      (familyTwist_good θ A hAfinite (p.1 + p.2)).mpr fun j hj => by
        have h3' : (p.1 + p.2).2 = s.2 := congrArg Prod.snd h3
        rw [h3']
        exact (familyTwist_good θ A hAfinite s).mp hg j hj
    have hg2 : T.good p.2 := TwistSeries.good_right hg'
    by_cases hz : Xr.coeff p.2 = 0
    · simp only [hz, mul_zero, zero_mul]
    · have hXr' : b.repr (τ p.2.1 p.2.2) r ≠ 0 := by
        rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨h2, hg2⟩] at hz
        exact hz
      have hev : Even (bulkOddExp θ p.2.2) :=
        bulkOddExp_even_of_repr_ne_zero hb hr θ (fun l m => τ l m) hpar p.2.1 p.2.2 hXr'
      have hΔ : Even (bulkCrossExp θ p.1.2 p.2.2 + bulkCrossExp θ p.2.2 p.1.2) := by
        refine even_bulkCrossExp_add_of_good θ (a := p.1.2) (b := p.2.2) (s := s.2) ?_ ?_ hev
        · have h3' : (p.1 + p.2).2 = s.2 := congrArg Prod.snd h3
          rw [← h3']
          rfl
        · exact (familyTwist_good θ A hAfinite s).mp hg
      have hsgn : T.sgn p.1 p.2 = T.sgn p.2 p.1 := by
        rw [familyTwist_sgn, familyTwist_sgn]
        have h1 : (-1 : ℂ) ^ (bulkCrossExp θ p.1.2 p.2.2 + bulkCrossExp θ p.2.2 p.1.2) = 1 :=
          Even.neg_one_pow hΔ
        rw [pow_add] at h1
        have h2' : (-1 : ℂ) ^ bulkCrossExp θ p.2.2 p.1.2 *
            (-1 : ℂ) ^ bulkCrossExp θ p.2.2 p.1.2 = 1 := by
          rw [← pow_add]
          exact Even.neg_one_pow ⟨bulkCrossExp θ p.2.2 p.1.2, rfl⟩
        have e1 : (-1 : ℂ) ^ bulkCrossExp θ p.1.2 p.2.2 =
            (-1 : ℂ) ^ bulkCrossExp θ p.1.2 p.2.2 *
              ((-1 : ℂ) ^ bulkCrossExp θ p.2.2 p.1.2 * (-1 : ℂ) ^ bulkCrossExp θ p.2.2 p.1.2) := by
          rw [h2', mul_one]
        rw [← mul_assoc, h1, one_mul] at e1
        exact e1
      rw [hsgn, mul_assoc (T.sgn p.2 p.1) (Xr.coeff p.2) (Xi.coeff p.1),
        mul_assoc (T.sgn p.2 p.1) (Xi.coeff p.1) (Xr.coeff p.2),
        mul_comm (Xr.coeff p.2) (Xi.coeff p.1)]
  have hreindex : ∑ p ∈ T.anti s, T.sgn p.1 p.2 * Xr.coeff p.1 * Xi.coeff p.2 =
      ∑ p ∈ T.anti s, T.sgn p.2 p.1 * Xr.coeff p.2 * Xi.coeff p.1 := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image Prod.swap_injective.injOn]
    exact Finset.sum_congr rfl fun x _ => rfl
  rw [TwistSeries.coeff_mul Xi Xr ⟨hK, hg⟩, TwistSeries.coeff_mul Xr Xi ⟨hK, hg⟩, hreindex]
  exact Finset.sum_congr rfl fun p hp => (hterm p hp).symm

end HodgeAtoms
