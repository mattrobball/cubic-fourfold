module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- The canonical shift by an integer `n`: `n` copies of `s` for `n ≥ 0`, and
`(-n)` copies of `q` for `n < 0`, written uniformly as a sum of two natural
multiples. -/
theorem fourierChamberShift_of_nonneg {L : Type*} [AddCommGroup L] {s q : L} {n : ℤ}
    (hn : 0 ≤ n) :
    n.toNat • s + (-n).toNat • q = n.toNat • s := by
  have h : (-n).toNat = 0 := Int.toNat_of_nonpos (by omega)
  simp [h]

/-- The canonical shift by a nonpositive integer is a natural multiple of `q`. -/
theorem fourierChamberShift_of_nonpos {L : Type*} [AddCommGroup L] {s q : L} {n : ℤ}
    (hn : n ≤ 0) :
    n.toNat • s + (-n).toNat • q = (-n).toNat • q := by
  have h : n.toNat = 0 := Int.toNat_of_nonpos hn
  simp [h]

/-- An additive map sending `s` to `1` and `q` to `-1` sends the canonical
shift by `n` to `n`. -/
theorem fourierChamberShift_g {L : Type*} [AddCommGroup L] {s q : L} {g : L →+ ℤ}
    (hgs : g s = 1) (hgq : g q = -1) (n : ℤ) :
    g (n.toNat • s + (-n).toNat • q) = n := by
  have hcast : ((n.toNat : ℤ) - ((-n).toNat : ℤ)) = n := by omega
  rw [map_add, map_nsmul, map_nsmul, hgs, hgq]
  simp only [nsmul_eq_mul, Int.cast_id, mul_one, mul_neg, mul_one]
  omega

/-- The canonical shift by any integer lies in every submonoid containing
`s` and `q`. -/
theorem fourierChamberShift_mem {L : Type*} [AddCommGroup L] {M : AddSubmonoid L}
    {s q : L} (hs : s ∈ M) (hq : q ∈ M) (n : ℤ) :
    n.toNat • s + (-n).toNat • q ∈ M := by
  exact add_mem (M.nsmul_mem hs _) (M.nsmul_mem hq _)

/-- The canonical shift by the difference of two naturals is the pair of
multiples left after removing the common minimum. -/
theorem fourierChamberShift_int_sub_nat {L : Type*} [AddCommGroup L] {s q : L}
    (i j : ℕ) :
    ((i : ℤ) - (j : ℤ)).toNat • s + (-((i : ℤ) - (j : ℤ))).toNat • q =
      (i - min i j) • s + (j - min i j) • q := by
  rcases le_total i j with h | h
  · have h1 : ((i : ℤ) - (j : ℤ)).toNat = 0 := by omega
    have h2 : (-((i : ℤ) - (j : ℤ))).toNat = j - i := by omega
    rw [min_eq_left h]
    simp [h1, h2]
  · have h1 : ((i : ℤ) - (j : ℤ)).toNat = i - j := by omega
    have h2 : (-((i : ℤ) - (j : ℤ))).toNat = 0 := by omega
    have h3 : j - i = 0 := Nat.sub_eq_zero_of_le h
    rw [min_eq_right h, h1, h2]
    simp

end HodgeAtoms
