module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api

/-!
Elements of the positive Fourier target with prescribed coefficients.
-/

public section

open scoped DirectSum

namespace HodgeAtoms

/-- A family of cohomology classes, indexed by curve and Laurent exponents, bulk monomials and
powers of `z`, which vanishes at the excluded indices and whose components satisfy the weight
condition, is the family of coefficients of an element of the positive Fourier target. The
exponent of the Laurent variable has negative weight, so the weight condition bounds the powers of
`z` and the poles. -/
theorem exists_fourierTargetPositivePiece_coeff {F L J : Type} [TopologicalSpace F]
    (allowed : L × ℤ → Prop) (wt : L → ℤ) (du : ℤ) (hdu : du < 0) (bulk : J → ℤ) (w : ℤ)
    (c : L × ℤ → (J →₀ ℕ) → ℕ → OrdinaryCohomologyRing F ℂ)
    (h0 : ∀ l m z, (¬ allowed l ∨ ∃ j, Odd (bulk j) ∧ 1 < m j) → c l m z = 0)
    (hc : ∀ l m (z n : ℕ), (c l m z) n ≠ 0 →
      wt l.1 + l.2 * du + m.sum (fun j e => (e : ℤ) * bulk j) + 2 * (z : ℤ) + n = w) :
    ∃ v : fourierTargetPositivePiece F L J allowed (fun l => wt l.1 + l.2 * du) bulk w,
      ∀ l m z, (v.val l m).coeff z = c l m z := by
  have hex : ∀ l m z, c l m z ≠ 0 → ∃ n : ℕ,
      wt l.1 + l.2 * du + m.sum (fun j e => (e : ℤ) * bulk j) + 2 * (z : ℤ) + n = w := by
    intro l m z h
    obtain ⟨n, hn⟩ : ∃ n, (c l m z) n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (DFinsupp.ext hall)
    exact ⟨n, hc l m z n hn⟩
  have hfin : ∀ l m, ∃ B : ℕ, ∀ z, B ≤ z → c l m z = 0 := by
    intro l m
    refine ⟨(w - (wt l.1 + l.2 * du + m.sum (fun j e => (e : ℤ) * bulk j))).toNat + 1,
      fun z hz => ?_⟩
    by_contra h
    obtain ⟨n, hn⟩ := hex l m z h
    omega
  choose B hB using hfin
  let v : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ) := fun l m =>
    ∑ z ∈ Finset.range (B l m), Polynomial.monomial z (c l m z)
  have hv : ∀ l m z, (v l m).coeff z = c l m z := by
    intro l m z
    simp only [v, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' (Finset.range (B l m)) z (fun z => c l m z)]
    split_ifs with h
    · rfl
    · exact (hB l m z (not_lt.mp fun hlt => h (Finset.mem_range.mpr hlt))).symm
  refine ⟨⟨v, mem_fourierTargetPositivePiece_iff.mpr ⟨?_, ?_, ?_⟩⟩, hv⟩
  · intro l m h
    refine Polynomial.ext fun z => ?_
    rw [hv, h0 l m z h, Polynomial.coeff_zero]
  · intro l m
    refine ⟨-|w - wt l - m.sum (fun j e => (e : ℤ) * bulk j)|, fun k hk => ?_⟩
    refine Polynomial.ext fun z => ?_
    rw [hv, Polynomial.coeff_zero]
    by_contra h
    obtain ⟨n, hn⟩ := hex (l, k) m z h
    have h1 := le_abs_self (w - wt l - m.sum (fun j e => (e : ℤ) * bulk j))
    have h2 : -k ≤ k * du := by nlinarith [abs_nonneg (w - wt l - m.sum (fun j e => (e : ℤ) * bulk j))]
    dsimp only at hn
    omega
  · intro l m z n h
    rw [hv] at h
    exact hc l m z n h

/-- Finite families of homogeneous classes with an array of scalar coefficients, whose nonzero
entries satisfy the weight condition, give an element of the positive Fourier target. The curve
exponents are indexed by `val` and the bulk monomials by `E`; the element is zero elsewhere. -/
theorem exists_fourierTargetPositivePiece_of_array {F L J M B K : Type} [TopologicalSpace F]
    [Fintype K] (allowed : L × ℤ → Prop) (wt : L → ℤ) (du : ℤ) (hdu : du < 0) (θ : J → ℤ) (w : ℤ)
    (val : M → L) (hval : Function.Injective val) (hallowed : ∀ β k, allowed (val β, k))
    (E : B → J →₀ ℕ) (hE : Function.Injective E) (hle : ∀ ν j, Odd (θ j) → E ν j ≤ 1)
    (b : K → OrdinaryCohomologyRing F ℂ) (deg : K → ℕ)
    (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α)
    (sgn : B → ℤ) (x : K → M → B → ℕ → ℤ → ℂ)
    (hx : ∀ i β ν z k, x i β ν z k ≠ 0 →
      wt (val β) + k * du + (E ν).sum (fun j e => (e : ℤ) * θ j) + 2 * (z : ℤ) + deg i = w) :
    ∃ v : fourierTargetPositivePiece F L J allowed (fun l => wt l.1 + l.2 * du) θ w,
      (∀ β ν z k, (v.val (val β, k) (E ν)).coeff z = sgn ν • ∑ i, x i β ν z k • b i) ∧
      ∀ l m, v.val l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
  classical
  let c : L × ℤ → (J →₀ ℕ) → ℕ → OrdinaryCohomologyRing F ℂ := fun l m z =>
    if h : (∃ β, val β = l.1) ∧ ∃ ν, E ν = m then
      sgn h.2.choose • ∑ i, x i h.1.choose h.2.choose z l.2 • b i
    else 0
  have hcval : ∀ β ν z k, c (val β, k) (E ν) z = sgn ν • ∑ i, x i β ν z k • b i := by
    intro β ν z k
    have h : (∃ β', val β' = (val β, k).1) ∧ ∃ ν', E ν' = E ν := ⟨⟨β, rfl⟩, ⟨ν, rfl⟩⟩
    have h1 : h.1.choose = β := hval h.1.choose_spec
    have h2 : h.2.choose = ν := hE h.2.choose_spec
    simp only [c, dite_eq_left h, h1, h2]
  have hcne : ∀ l m z, c l m z ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro l m z h
    by_contra hn
    exact h (dite_eq_right (c := (∃ β, val β = l.1) ∧ ∃ ν, E ν = m) hn)
  obtain ⟨v, hv⟩ := exists_fourierTargetPositivePiece_coeff (F := F) allowed wt du hdu θ w c
    (by
      intro l m z h
      by_contra hne
      obtain ⟨⟨β, hβ⟩, ν, hν⟩ := hcne l m z hne
      rcases h with h | ⟨j, hj, hj'⟩
      · exact h (by rw [← Prod.eta l, ← hβ]; exact hallowed β l.2)
      · exact absurd (hν ▸ hle ν j hj) (not_le.mpr hj'))
    (by
      rintro ⟨l, k⟩ m z n h
      obtain ⟨⟨β, hβ⟩, ν, hν⟩ := hcne (l, k) m z fun h0 => h (by rw [h0]; rfl)
      simp only at hβ
      subst hβ hν
      rw [hcval] at h
      have hsum : (∑ i, x i β ν z k • b i) n ≠ 0 := fun h0 => h (by
        rw [DirectSum.smul_apply, h0, smul_zero])
      rw [DFinsupp.finsetSum_apply] at hsum
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      obtain ⟨α, hα⟩ := hb i
      have hx0 : x i β ν z k ≠ 0 := fun h0 => hi (by rw [h0, zero_smul]; rfl)
      have hn : deg i = n := by
        by_contra hne
        refine hi ?_
        rw [DirectSum.smul_apply, hα, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne), smul_zero]
      rw [← hn]
      exact hx i β ν z k hx0)
  refine ⟨v, fun β ν z k => (hv _ _ _).trans (hcval β ν z k), fun l m h => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, (v.val l m).coeff z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h (Polynomial.ext fun z => (hall z).trans (Polynomial.coeff_zero z).symm)
  exact hcne l m z (hv l m z ▸ hz)

end HodgeAtoms
