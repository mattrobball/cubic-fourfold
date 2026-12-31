module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Flat.NonZeroDivisors

public section

namespace HodgeAtoms.Stack

/-- Nonzero fractions on a finite family of separated components admit a common numerator and
nonzerodivisor denominator. -/
@[blueprint "chart_refinement_fraction_glue"]
theorem chartRefinementFractionGlue {R ι : Type*} [CommRing R] [Finite ι]
    (K : ι → Type*) [∀ i, Field (K i)] (φ : ∀ i, R →+* K i)
    (hdet : ∀ x : R, (∀ i, φ i x = 0) → x = 0)
    (hsep : ∀ i j, i ≠ j → ∃ x : R, φ i x ≠ 0 ∧ φ j x = 0)
    (v : ∀ i, K i)
    (hval : ∀ i, v i ≠ 0)
    (hfrac : ∀ i, ∃ a b : R, φ i b ≠ 0 ∧ v i * φ i b = φ i a) :
    ∃ c d : nonZeroDivisors R, ∀ i, φ i c.val = v i * φ i d.val := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  choose a b hb hab using hfrac
  choose sep hsep_ne hsep_zero using hsep
  -- For each `i`, an element seen nonzero at `i` and zero at every other index:
  -- the product, over `j ≠ i`, of the separation elements for the pair `(i, j)`.
  have hex : ∀ i, ∃ e : R, φ i e ≠ 0 ∧ ∀ j, j ≠ i → φ j e = 0 := by
    intro i
    refine ⟨∏ j : {j // j ≠ i}, sep i j.1 (Ne.symm j.2), ?_, ?_⟩
    · rw [map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact hsep_ne i j.1 (Ne.symm j.2)
    · intro j hj
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (hsep_zero i j (Ne.symm hj))
  choose E hE_ne hE_zero using hex
  -- The glued numerator and denominator.
  set c0 : R := ∑ i, E i * a i with hc0
  set d0 : R := ∑ i, E i * b i with hd0
  have hφc : ∀ i, φ i c0 = φ i (E i) * φ i (a i) := by
    intro i
    rw [hc0, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_mul]
    · intro k _ hk
      rw [map_mul, hE_zero k i (Ne.symm hk), zero_mul]
    · simp
  have hφd : ∀ i, φ i d0 = φ i (E i) * φ i (b i) := by
    intro i
    rw [hd0, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_mul]
    · intro k _ hk
      rw [map_mul, hE_zero k i (Ne.symm hk), zero_mul]
    · simp
  have ha_ne : ∀ i, φ i (a i) ≠ 0 := by
    intro i
    rw [← hab i]
    exact mul_ne_zero (hval i) (hb i)
  have hd_ne : ∀ i, φ i d0 ≠ 0 := by
    intro i
    rw [hφd i]
    exact mul_ne_zero (hE_ne i) (hb i)
  have hc_ne : ∀ i, φ i c0 ≠ 0 := by
    intro i
    rw [hφc i]
    exact mul_ne_zero (hE_ne i) (ha_ne i)
  -- An element nonzero at every component is a nonzerodivisor, by joint detection.
  have key : ∀ z : R, (∀ i, φ i z ≠ 0) → z ∈ nonZeroDivisors R := by
    intro z hz
    rw [mem_nonZeroDivisors_iff]
    constructor
    · intro x hx
      apply hdet
      intro i
      have hprod : φ i z * φ i x = 0 := by
        rw [← map_mul, hx, map_zero]
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd h (hz i)
      · exact h
    · intro x hx
      apply hdet
      intro i
      have hprod : φ i x * φ i z = 0 := by
        rw [← map_mul, hx, map_zero]
      rcases mul_eq_zero.mp hprod with h | h
      · exact h
      · exact absurd h (hz i)
  refine ⟨⟨c0, key c0 hc_ne⟩, ⟨d0, key d0 hd_ne⟩, ?_⟩
  intro i
  rw [hφc i, hφd i, ← hab i]
  ring

end HodgeAtoms.Stack

