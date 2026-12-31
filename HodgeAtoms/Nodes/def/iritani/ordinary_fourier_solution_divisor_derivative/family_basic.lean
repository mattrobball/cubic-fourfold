module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api

public section

open scoped Classical

namespace HodgeAtoms

section

variable {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

/-- Series over the family twist whose supports have fixed parities commute with the Koszul
sign. -/
theorem familyTwistSeries_mul_comm (f g : TwistSeries (familyTwist θ A hA)) (p q : ℤ)
    (hf : ∀ s, f.coeff s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd p))
    (hg : ∀ s, g.coeff s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd q)) :
    f * g = (if Odd p ∧ Odd q then (-1 : ℂ) else 1) • (g * f) := by
  refine TwistSeries.mul_eq_smul_mul f g _ fun s t hs ht hgood => ?_
  rw [familyTwist_sgn, familyTwist_sgn]
  have hgood' : ∀ j, Odd (θ j) → (s + t).2 j ≤ 1 := by
    intro j hj
    exact (familyTwist_good θ A hA (s + t)).mp hgood j hj
  have hzero : ((s.2.sum fun j n => if Odd (θ j) then n * (t.2 j) else 0) : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Odd (θ j)
    · have h1 : s.2 j + t.2 j ≤ 1 := by
        have h2 := hgood' j hj
        simpa [Finsupp.add_apply] using h2
      show (if Odd (θ j) then s.2 j * t.2 j else 0) = 0
      rw [if_pos hj]
      rcases Nat.eq_zero_or_pos (s.2 j) with h | h
      · rw [h, zero_mul]
      · rw [show t.2 j = 0 by omega, mul_zero]
    · exact if_neg hj
  have hcast := bulkCrossExp_cast_add θ s.2 t.2
  rw [hzero, Nat.cast_zero, add_zero] at hcast
  have hsplit : (-1 : ℂ) ^ bulkCrossExp θ s.2 t.2 =
      (-1 : ℂ) ^ (bulkOddExp θ s.2 * bulkOddExp θ t.2) * (-1 : ℂ) ^ bulkCrossExp θ t.2 s.2 := by
    rw [← pow_add]
    refine bulkNegOnePow_eq_of_cast_eq ?_
    push_cast
    rw [← hcast, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hsplit]
  congr 1
  have h1 := hf s hs
  have h2 := hg t ht
  by_cases hp : Odd p <;> by_cases hq : Odd q
  · rw [if_pos ⟨hp, hq⟩, Odd.neg_one_pow (Nat.odd_mul.mpr ⟨h1.mpr hp, h2.mpr hq⟩)]
  · rw [if_neg fun h => hq h.2, Even.neg_one_pow]
    exact Nat.even_mul.mpr (Or.inr (Nat.not_odd_iff_even.mp fun h => hq (h2.mp h)))
  · rw [if_neg fun h => hp h.1, Even.neg_one_pow]
    exact Nat.even_mul.mpr (Or.inl (Nat.not_odd_iff_even.mp fun h => hp (h1.mp h)))
  · rw [if_neg fun h => hp h.1, Even.neg_one_pow]
    exact Nat.even_mul.mpr (Or.inl (Nat.not_odd_iff_even.mp fun h => hp (h1.mp h)))

/-- A scalar family supported in `A` with a fixed parity profile. -/
theorem familySeries_coeff_ne_zero_apply {F : L × (J →₀ ℕ) → ℂ} {s : L × (J →₀ ℕ)}
    (h : (familySeries θ A hA F).coeff s ≠ 0) : F s ≠ 0 := by
  by_contra h0
  apply h
  rw [familySeries_coeff, h0, ite_self]

/-- Two scalar families of fixed parity commute up to the Koszul sign. -/
theorem familySeries_mul_comm {I : Type*} [LinearOrder I]
    (x y : I → L × (J →₀ ℕ) → ℂ)
    (hx : ∀ i s, s ∉ A → x i s = 0) (hy : ∀ i s, s ∉ A → y i s = 0)
    (ϑ : I → ℤ) (hpx : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (hpy : ∀ i s, y i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i))) (i j : I) :
    familySeries θ A hA (x i) * familySeries θ A hA (y j) =
      superSwapSign ϑ i j • (familySeries θ A hA (y j) * familySeries θ A hA (x i)) := by
  have hfx : ∀ s, (familySeries θ A hA (x i)).coeff s ≠ 0 →
      (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)) := fun s hs =>
    hpx i s (familySeries_coeff_ne_zero_apply θ A hA hs)
  have hfy : ∀ s, (familySeries θ A hA (y j)).coeff s ≠ 0 →
      (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ j)) := fun s hs =>
    hpy j s (familySeries_coeff_ne_zero_apply θ A hA hs)
  rw [familyTwistSeries_mul_comm θ A hA _ _ (ϑ i) (ϑ j) hfx hfy, superSwapSign_def]

/-- The Novikov series of a class is central. -/
theorem novikovSeries_mul_comm {D : Type*} (e : D → L) (χ : D → ℂ) (d : D)
    (f : TwistSeries (familyTwist θ A hA)) :
    novikovSeries θ A hA e χ d * f = f * novikovSeries θ A hA e χ d := by
  have hmain := TwistSeries.mul_eq_smul_mul f (novikovSeries θ A hA e χ d) 1
    fun p q hp hq hgood => by
      rw [familyTwist_sgn, familyTwist_sgn, one_mul]
      have hq' : q = (e d, 0) := novikovSeries_coeff_ne_zero θ A hA e χ d q hq
      subst hq'
      have hcross : bulkCrossExp θ p.2 (0 : J →₀ ℕ) = 0 := by
        rw [bulkCrossExp_def]
        simp
      have hcross' : bulkCrossExp θ (0 : J →₀ ℕ) p.2 = 0 := by
        rw [bulkCrossExp_def]
        simp
      rw [hcross, hcross']
  simpa using hmain.symm

/-- The Novikov series of a sum of classes is the product of the two series. -/
theorem novikovSeries_mul {D : Type*} [AddCommMonoid D] (e : D → L) (χ : D → ℂ)
    (he : ∀ d, (e d, 0) ∈ A) (hadd : ∀ d d', e (d + d') = e d + e d')
    (hχ : ∀ d d', χ (d + d') = χ d * χ d') (d d' : D) :
    novikovSeries θ A hA e χ d * novikovSeries θ A hA e χ d' =
      novikovSeries θ A hA e χ (d + d') := by
  have hcoeff_self : ∀ d0 : D, (novikovSeries θ A hA e χ d0).coeff (e d0, 0) = χ d0 := by
    intro d0
    rw [novikovSeries_def, familySeries_coeff, if_pos ⟨(familyTwist_mem_K θ A hA _).mpr (he d0),
      (familyTwist_good θ A hA _).mpr fun j _ => Nat.zero_le _⟩, if_pos rfl]
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rcases s with ⟨l, m⟩
  rw [TwistSeries.coeff_mul _ _ ⟨hK, hg⟩]
  by_cases htarget : (l, m) = (e (d + d'), 0)
  · have hl : l = e (d + d') := congrArg Prod.fst htarget
    have hm : m = 0 := congrArg Prod.snd htarget
    subst hl
    subst hm
    rw [Finset.sum_eq_single ((e d, 0), (e d', 0))]
    · rw [hcoeff_self d, hcoeff_self d', hcoeff_self (d + d'), familyTwist_sgn,
        bulkCrossExp_def, Finsupp.sum_zero_index, pow_zero, one_mul, hχ]
    · intro p hp hne
      obtain ⟨-, -, hsum'⟩ := ((familyTwist θ A hA).mem_anti _ _).mp hp
      by_cases hp1 : (novikovSeries θ A hA e χ d).coeff p.1 = 0
      · simp [hp1]
      · by_cases hp2 : (novikovSeries θ A hA e χ d').coeff p.2 = 0
        · simp [hp2]
        · exfalso
          apply hne
          have h1 := novikovSeries_coeff_ne_zero θ A hA e χ d p.1 hp1
          have h2 := novikovSeries_coeff_ne_zero θ A hA e χ d' p.2 hp2
          exact Prod.ext h1 h2
    · intro hnot
      have hmem : (((e d, 0), (e d', 0)) : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ∈
          (familyTwist θ A hA).anti (e (d + d'), 0) := by
        refine ((familyTwist θ A hA).mem_anti _ _).mpr ⟨?_, ?_, ?_⟩
        · exact (familyTwist_mem_K θ A hA _).mpr (he d)
        · exact (familyTwist_mem_K θ A hA _).mpr (he d')
        · show ((e d, (0 : J →₀ ℕ)) + (e d', 0) : L × (J →₀ ℕ)) = (e (d + d'), 0)
          refine Prod.ext ?_ (by simp)
          show e d + e d' = e (d + d')
          rw [hadd]
      exact absurd hmem hnot
  · have hcoeff : (novikovSeries θ A hA e χ (d + d')).coeff (l, m) = 0 := by
      by_contra hc
      exact htarget (novikovSeries_coeff_ne_zero θ A hA e χ (d + d') (l, m) hc)
    rw [hcoeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨-, -, hsum'⟩ := ((familyTwist θ A hA).mem_anti _ _).mp hp
    by_cases hp1 : (novikovSeries θ A hA e χ d).coeff p.1 = 0
    · simp [hp1]
    · by_cases hp2 : (novikovSeries θ A hA e χ d').coeff p.2 = 0
      · simp [hp2]
      · exfalso
        apply htarget
        have h1 := novikovSeries_coeff_ne_zero θ A hA e χ d p.1 hp1
        have h2 := novikovSeries_coeff_ne_zero θ A hA e χ d' p.2 hp2
        have hs : p.1 + p.2 = (l, m) := hsum'
        rw [h1, h2] at hs
        rw [← hs]
        refine Prod.ext ?_ (by simp)
        show e d + e d' = e (d + d')
        rw [hadd]

/-- Multiplication of a series by the additive functional `chi` on its exponent. -/
abbrev chiSeries (chi : L →+ ℂ) (F : TwistSeries (familyTwist θ A hA)) :
    TwistSeries (familyTwist θ A hA) where
  coeff s := chi s.1 * F.coeff s
  coeff_eq_zero s h := by rw [F.coeff_eq_zero s h, mul_zero]

theorem chiSeries_coeff (chi : L →+ ℂ) (F : TwistSeries (familyTwist θ A hA))
    (s : L × (J →₀ ℕ)) :
    (chiSeries θ A hA chi F).coeff s = chi s.1 * F.coeff s := rfl

end

end HodgeAtoms
