module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.HahnSeries.PowerSeries

public section

namespace HodgeAtoms

/-- General algebra step: a polynomial denominator with coefficients in the centre
and a unit leading coefficient clears some Laurent series coefficient by coefficient
to a given numerator polynomial. -/
theorem exists_laurentSeries_coeff_sum_eq {A : Type*} [Semiring A] [Algebra ℂ A]
    {s : Polynomial (Subalgebra.center ℂ A)} (hs : IsUnit s.leadingCoeff)
    (p : Polynomial A) :
    ∃ e : LaurentSeries A, ∀ n : ℤ,
      (s.map (Subalgebra.center ℂ A).val.toRingHom).sum (fun k a => a * e.coeff (n + k)) =
        if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  letI : Ring A := Algebra.semiringToRing ℂ
  letI : Ring (Subalgebra.center ℂ A) := Algebra.semiringToRing ℂ
  obtain ⟨u, hu⟩ := hs
  set N := s.natDegree with hN
  set φ : PowerSeries (Subalgebra.center ℂ A) :=
    PowerSeries.mk (fun j => if j ≤ N then s.coeff (N - j) else 0) with hφ
  have hφ0 : PowerSeries.constantCoeff φ = (u : Subalgebra.center ℂ A) := by
    rw [hφ, PowerSeries.constantCoeff_mk]
    show (if (0 : ℕ) ≤ N then s.coeff (N - 0) else 0) = (u : Subalgebra.center ℂ A)
    rw [if_pos (Nat.zero_le N), Nat.sub_zero]
    exact hu.symm
  set f : (Subalgebra.center ℂ A) →+* A :=
    (Subalgebra.center ℂ A).val.toRingHom with hf
  set φA : PowerSeries A := PowerSeries.map f φ with hφA
  set invA : PowerSeries A := PowerSeries.map f (φ.invOfUnit u) with hinvA
  have hprodA : φA * invA = 1 := by
    rw [hφA, hinvA, ← map_mul, PowerSeries.mul_invOfUnit φ u hφ0, map_one]
  set Φ : LaurentSeries A := HahnSeries.ofPowerSeries ℤ A φA with hΦ
  set Inv : LaurentSeries A := HahnSeries.ofPowerSeries ℤ A invA with hInv
  have hprod : Φ * Inv = 1 := by
    rw [hΦ, hInv, ← map_mul, hprodA, map_one]
  have hcoeff_sum : ∀ (t : Finset ℕ) (g : ℕ → LaurentSeries A) (m : ℤ),
      (∑ i ∈ t, g i).coeff m = ∑ i ∈ t, (g i).coeff m := by
    intro t g m
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]
  have hsingle_sum : ∀ (q : Polynomial A) (m : ℤ),
      (q.sum (fun k a => HahnSeries.single (-(k : ℤ)) a)).coeff m =
        if m ≤ 0 then q.coeff (-m).toNat else 0 := by
    intro q m
    rw [Polynomial.sum_def, hcoeff_sum]
    have hterm : ∀ k ∈ q.support, (HahnSeries.single (-(k : ℤ)) (q.coeff k)).coeff m =
        if -(k : ℤ) = m then q.coeff k else 0 := by
      intro k _
      rw [HahnSeries.coeff_single]
      by_cases h : -(k : ℤ) = m
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (fun hm => h hm.symm), if_neg h]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m ≤ 0
    · rw [if_pos hm]
      set j0 := (-m).toNat with hj0
      have hj0cast : ((j0 : ℤ)) = -m := by
        rw [hj0]; exact Int.toNat_of_nonneg (by omega)
      have hjeq : ∀ k : ℕ, (-(k : ℤ) = m) ↔ k = j0 := by
        intro k; constructor <;> intro h <;> omega
      simp only [hjeq]
      rw [Finset.sum_ite_eq']
      by_cases hmem : j0 ∈ q.support
      · rw [if_pos hmem]
      · rw [if_neg hmem, Polynomial.notMem_support_iff.mp hmem]
    · rw [if_neg hm]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      omega
  have hΦcoeff : ∀ j : ℤ, Φ.coeff j =
      if 0 ≤ j then (if j.toNat ≤ N then (s.map f).coeff (N - j.toNat) else 0) else 0 := by
    intro j
    by_cases hj : 0 ≤ j
    · rw [if_pos hj]
      have hjcast : ((j.toNat : ℤ)) = j := Int.toNat_of_nonneg hj
      have h1 : Φ.coeff j = PowerSeries.coeff j.toNat φA := by
        have h := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := A) φA j.toNat
        rw [hΦ]
        rwa [hjcast] at h
      rw [h1, hφA, PowerSeries.coeff_map, hφ, PowerSeries.coeff_mk, Polynomial.coeff_map]
      by_cases hle : j.toNat ≤ N
      · rw [if_pos hle, if_pos hle]
      · rw [if_neg hle, if_neg hle, map_zero]
    · rw [if_neg hj, hΦ, HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨k, hk⟩
      simp only [Nat.castOrderEmbedding_apply] at hk
      omega
  set den : Polynomial A := s.map f with hden
  set Sden : LaurentSeries A :=
    den.sum (fun k a => HahnSeries.single (-(k : ℤ)) a) with hSden
  set Fp : LaurentSeries A :=
    p.sum (fun k a => HahnSeries.single (-(k : ℤ)) a) with hFpdef
  have hle_den : den.natDegree ≤ N := by
    show (s.map f).natDegree ≤ N
    have h := Polynomial.natDegree_map_le (p := s) (f := f)
    omega
  have hΦeq : HahnSeries.single (N : ℤ) (1 : A) * Sden = Φ := by
    ext j
    rw [HahnSeries.coeff_single_mul, one_mul, hSden, hsingle_sum (s.map f) (j - (N : ℤ)),
      hΦcoeff j]
    by_cases hj0 : 0 ≤ j
    · by_cases hjN : j ≤ (N : ℤ)
      · have hidx : (-(j - (N : ℤ))).toNat = N - j.toNat := by omega
        rw [if_pos (by omega), if_pos hj0, if_pos (by omega), hidx]
      · push_neg at hjN
        rw [if_neg (by omega), if_pos hj0, if_neg (by omega)]
    · push_neg at hj0
      rw [if_pos (by omega), if_neg (by omega)]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hgt : N < (-(j - (N : ℤ))).toNat := by omega
      exact lt_of_le_of_lt hle_den hgt
  have hcomm : Commute (HahnSeries.single (N : ℤ) (1 : A)) Sden := by
    show HahnSeries.single (N : ℤ) (1 : A) * Sden = Sden * HahnSeries.single (N : ℤ) (1 : A)
    ext j
    rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_mul_single]
    simp
  set e : LaurentSeries A := (HahnSeries.single (N : ℤ) (1 : A) * Inv) * Fp with he
  have hkey : Sden * e = Fp := by
    rw [he]
    calc Sden * ((HahnSeries.single (N : ℤ) (1 : A) * Inv) * Fp)
        = (Sden * (HahnSeries.single (N : ℤ) (1 : A) * Inv)) * Fp := (mul_assoc _ _ _).symm
      _ = ((Sden * HahnSeries.single (N : ℤ) (1 : A)) * Inv) * Fp := by
          rw [mul_assoc Sden (HahnSeries.single (N : ℤ) (1 : A)) Inv]
      _ = (Φ * Inv) * Fp := by rw [hcomm.symm.eq, hΦeq]
      _ = Fp := by rw [hprod, one_mul]
  refine ⟨e, fun n => ?_⟩
  have hleft : den.sum (fun k a => a * e.coeff (n + k)) = (Sden * e).coeff n := by
    have hSden' : Sden = ∑ k ∈ den.support, HahnSeries.single (-(k : ℤ)) (den.coeff k) := by
      rw [hSden, Polynomial.sum_def]
    rw [hSden', Finset.sum_mul, hcoeff_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (fun a => a * e.coeff (n + (k : ℤ))) (den.coeff k) =
      (HahnSeries.single (-(k : ℤ)) (den.coeff k) * e).coeff n
    rw [HahnSeries.coeff_single_mul]
    have hidx : n - (-(k : ℤ)) = n + (k : ℤ) := by ring
    rw [hidx]
  calc (s.map f).sum (fun k a => a * e.coeff (n + k))
      = (Sden * e).coeff n := hleft
    _ = Fp.coeff n := by rw [hkey]
    _ = if n ≤ 0 then p.coeff (-n).toNat else 0 := by rw [hFpdef, hsingle_sum p n]

end HodgeAtoms
