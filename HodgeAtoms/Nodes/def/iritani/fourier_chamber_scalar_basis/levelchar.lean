module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Int.Defs
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.shift
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.normal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- A level set is unchanged by adding a chamber element: if subtracting
`i` copies of `s` and `j` copies of `q` from `l` lands in the chamber, so
does the same subtraction from `l + a` for `a` in the chamber. -/
theorem fourierChamberWords_level_add_mem {L : Type*} [AddCommGroup L]
    {C : AddSubmonoid L} {s q : L} {k : ℕ} {l a : L}
    (hl : l ∈ {l | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C})
    (ha : a ∈ C) :
    l + a ∈ {l | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C} := by
  obtain ⟨i, j, hij, hm⟩ := hl
  refine ⟨i, j, hij, ?_⟩
  have heq : (l + a) - (i • s + j • q) = (l - (i • s + j • q)) + a := by abel
  rw [heq]
  exact add_mem hm ha

/-- Characterization of the level of a normal-form exponent: `d + shift n`
with `d ∈ Q` lies in level `k` exactly when some number `j₀` of copies of
`s + q` can be removed from `d` staying in `Q`, where `|n| + 2j₀ ≥ k`. -/
theorem fourierChamberWords_mem_level_iff {L : Type*} [AddCommGroup L]
    {C Q : AddSubmonoid L} {s q : L} (hQ : Q ≤ C)
    (hC : ∀ l ∈ C, ∃ d ∈ Q, ∃ i j : ℕ, l = d + (i • s + j • q))
    {g : L →+ ℤ} (hgQ : ∀ d ∈ Q, g d = 0) (hgs : g s = 1) (hgq : g q = -1)
    {k : ℕ} {n : ℤ} {d : L} (hd : d ∈ Q) :
    d + (n.toNat • s + (-n).toNat • q) ∈
        {l | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C} ↔
      ∃ j₀ : ℕ, k ≤ n.natAbs + 2 * j₀ ∧ d - j₀ • (s + q) ∈ Q := by
  have hshift_g : g (n.toNat • s + (-n).toNat • q) = n :=
    fourierChamberShift_g hgs hgq n
  constructor
  · intro hmem
    obtain ⟨i, j, hij, hexC⟩ := hmem
    obtain ⟨d', hd', I, Jc, hex_eq⟩ := hC _ hexC
    have hg1 : (I : ℤ) - (Jc : ℤ) = n - (i : ℤ) + (j : ℤ) := by
      have h1 := congrArg g hex_eq
      simp only [map_sub, map_add, map_nsmul, hgQ d hd, hgQ d' hd', hshift_g,
        hgs, hgq, nsmul_eq_mul, mul_one, mul_neg, zero_add] at h1
      omega
    have hE0 : d + (n.toNat • s + (-n).toNat • q) =
        d' + (I • s + Jc • q) + (i • s + j • q) := by
      rw [← hex_eq]; abel
    have hE : d + (n.toNat • s + (-n).toNat • q) =
        d' + ((I + i) • s + (Jc + j) • q) := by
      rw [hE0, add_nsmul, add_nsmul]; abel
    by_cases hn : 0 ≤ n
    · have hcast : ((n.toNat : ℤ)) = n := by omega
      have hnat : n.natAbs = n.toNat := by omega
      refine ⟨Jc + j, ?_, ?_⟩
      · rw [hnat]; omega
      · have hcoeff : I + i = n.toNat + (Jc + j) := by omega
        have hshift_exp : n.toNat • s + (-n).toNat • q = n.toNat • s :=
          fourierChamberShift_of_nonneg hn
        have hd_eq : d = d' + (Jc + j) • (s + q) := by
          have hE2 := hE
          rw [hshift_exp, hcoeff] at hE2
          simp only [add_nsmul] at hE2
          have h2 := congrArg (fun x : L => x - n.toNat • s) hE2
          simp only [add_sub_cancel_right] at h2
          rw [nsmul_add]
          simp only [add_nsmul]
          rw [h2]; abel
        rw [hd_eq, add_sub_cancel_right]
        exact hd'
    · have hn' : n ≤ 0 := le_of_not_ge hn
      have hcast : (((-n).toNat : ℤ)) = -n := by omega
      have hnat : n.natAbs = (-n).toNat := by omega
      refine ⟨I + i, ?_, ?_⟩
      · rw [hnat]; omega
      · have hcoeff : Jc + j = (-n).toNat + (I + i) := by omega
        have hshift_exp : n.toNat • s + (-n).toNat • q = (-n).toNat • q :=
          fourierChamberShift_of_nonpos hn'
        have hd_eq : d = d' + (I + i) • (s + q) := by
          have hE2 := hE
          rw [hshift_exp, hcoeff] at hE2
          simp only [add_nsmul] at hE2
          have h2 := congrArg (fun x : L => x - (-n).toNat • q) hE2
          simp only [add_sub_cancel_right] at h2
          rw [nsmul_add]
          simp only [add_nsmul]
          rw [h2]; abel
        rw [hd_eq, add_sub_cancel_right]
        exact hd'
  · intro hmem
    obtain ⟨j0, hineq, hd'⟩ := hmem
    by_cases hn : 0 ≤ n
    · have hnat : n.natAbs = n.toNat := by omega
      refine ⟨n.toNat + j0, j0, by omega, ?_⟩
      have heq : (d + (n.toNat • s + (-n).toNat • q)) -
            ((n.toNat + j0) • s + j0 • q) = d - j0 • (s + q) := by
        rw [fourierChamberShift_of_nonneg hn, add_nsmul, nsmul_add]; abel
      rw [heq]
      exact hQ hd'
    · have hn' : n ≤ 0 := le_of_not_ge hn
      have hnat : n.natAbs = (-n).toNat := by omega
      refine ⟨j0, (-n).toNat + j0, by omega, ?_⟩
      have heq : (d + (n.toNat • s + (-n).toNat • q)) -
            (j0 • s + ((-n).toNat + j0) • q) = d - j0 • (s + q) := by
        rw [fourierChamberShift_of_nonpos hn', add_nsmul, nsmul_add]; abel
      rw [heq]
      exact hQ hd'

/-- One least `j₀` works in the level characterization for every `d`: the
least natural with `k ≤ |n| + 2j₀` can be removed from every `d ∈ Q` whose
shifted exponent lies in level `k`, staying in `Q`. -/
theorem fourierChamberWords_level_uniform {L : Type*} [AddCommGroup L]
    {C Q : AddSubmonoid L} {s q : L} (hQ : Q ≤ C) (hy : s + q ∈ Q)
    (hC : ∀ l ∈ C, ∃ d ∈ Q, ∃ i j : ℕ, l = d + (i • s + j • q))
    {g : L →+ ℤ} (hgQ : ∀ d ∈ Q, g d = 0) (hgs : g s = 1) (hgq : g q = -1)
    (k : ℕ) (n : ℤ) :
    ∃ j₀ : ℕ, k ≤ n.natAbs + 2 * j₀ ∧
      ∀ d ∈ Q, d + (n.toNat • s + (-n).toNat • q) ∈
          {l | ∃ i j : ℕ, k ≤ i + j ∧ l - (i • s + j • q) ∈ C} →
        d - j₀ • (s + q) ∈ Q := by
  have hex : ∃ j0 : ℕ, k ≤ n.natAbs + 2 * j0 := ⟨k, by omega⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro d hd hmem
  obtain ⟨J, hJineq, hdJ⟩ :=
    (fourierChamberWords_mem_level_iff hQ hC hgQ hgs hgq hd).mp hmem
  have hj0le : Nat.find hex ≤ J := Nat.find_min' hex hJineq
  have heq : d - (Nat.find hex) • (s + q) =
      (d - J • (s + q)) + (J - Nat.find hex) • (s + q) := by
    have hJeq : J • (s + q) =
        (Nat.find hex) • (s + q) + (J - Nat.find hex) • (s + q) := by
      rw [← add_nsmul, Nat.add_sub_cancel' hj0le]
    rw [hJeq]; abel
  rw [heq]
  exact add_mem hdJ (Q.nsmul_mem hy _)

end HodgeAtoms
