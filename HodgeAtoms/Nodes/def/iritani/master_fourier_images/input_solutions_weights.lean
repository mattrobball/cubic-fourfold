module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations

public section

namespace HodgeAtoms

open scoped Classical in
/-- A nonzero coefficient of a convolution of positive inputs is homogeneous
of the expected weight: it comes from a term of `p` of the expected weight
and a homogeneous coefficient of a factor input, shifted by a curve class
in the cone. -/
theorem fourierInputConvolution_weights {D Λ J B R : Type*} {β : ℕ → Type*}
    [AddCommGroup Λ] [LinearOrder J] [Ring R] [Algebra ℂ R] [∀ n, Zero (β n)]
    (θ : J → ℤ) (coord : D → Λ) (wt : Λ → ℤ)
    (hwt_sub : ∀ x y, wt (x - y) = wt x - wt y)
    {C : Set Λ} (hCadd : ∀ {x y : Λ}, x ∈ C → y ∈ C → x + y ∈ C)
    (hcoordC : ∀ d, coord d ∈ C) (δ : B → ℤ) (w : ℤ)
    (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
    (vA : B × ℕ → Λ → (J →₀ ℕ) → Polynomial R) (ev : R → (n : ℕ) → β n)
    (hx : ∀ (l : Λ) (m : J →₀ ℕ) (K n : ℕ),
      ev ((if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
        ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1) s.2.1.2))).coeff K) n ≠ 0 →
      ∃ (d0 : D) (m0 : J →₀ ℕ) (b : B) (k0 n0 : ℕ), ((p d0 m0 (b, k0)).coeff n0) ≠ 0 ∧
        m0 ≤ m ∧ k0 ≤ K ∧ ev ((vA (b, n0) (l - coord d0) (m - m0)).coeff (K - k0)) n ≠ 0 ∧
        ∀ j, Odd (θ j) → m j ≤ 1)
    (hvgood : ∀ (b : B) (n0 : ℕ) (l : Λ) (m : J →₀ ℕ) (K n : ℕ),
      ev ((vA (b, n0) l m).coeff K) n ≠ 0 →
      l ∈ C ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
        (n : ℤ) + 2 * (K : ℤ) + wt l + (m.sum fun j e => (e : ℤ) * θ j) = δ b + 2 * (n0 : ℤ))
    (hpwt : ∀ (d : D) (m : J →₀ ℕ) (a : B) (k n : ℕ), ((p d m (a, k)).coeff n) ≠ 0 →
      wt (coord d) + (m.sum fun j e => (e : ℤ) * θ j) + δ a + 2 * (k : ℤ) + 2 * (n : ℤ) = w) :
    ∀ (l : Λ) (m : J →₀ ℕ) (K n : ℕ),
      ev ((if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
        ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1) s.2.1.2))).coeff K) n ≠ 0 →
      l ∈ C ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
        (n : ℤ) + 2 * (K : ℤ) + wt l + (m.sum fun j e => (e : ℤ) * θ j) = w := by
  intro l m K n hnz
  obtain ⟨d0, m0, b, k0, n0, hc, hle, hkle, hcomp, hoddfree⟩ := hx l m K n hnz
  obtain ⟨hcone, -, hwt_eq⟩ := hvgood b n0 (l - coord d0) (m - m0) (K - k0) n hcomp
  have hP := hpwt d0 m0 b k0 n0 hc
  have hbw' : (m0.sum fun j e => (e : ℤ) * θ j) + ((m - m0).sum fun j e => (e : ℤ) * θ j) =
      m.sum fun j e => (e : ℤ) * θ j := by
    conv_rhs => rw [← add_tsub_cancel_of_le hle]
    exact (Finsupp.sum_add_index' (h := fun (j : J) (e : ℕ) => (e : ℤ) * θ j)
      (fun a => by simp only [Nat.cast_zero, zero_mul])
      (fun a b₁ b₂ => by rw [Nat.cast_add, add_mul])).symm
  have hwtl : wt (l - coord d0) = wt l - wt (coord d0) := hwt_sub l (coord d0)
  have hkK : ((K - k0 : ℕ) : ℤ) + (k0 : ℤ) = (K : ℤ) := by omega
  refine ⟨?_, hoddfree, ?_⟩
  · have hl : l = (l - coord d0) + coord d0 := by rw [sub_add_cancel]
    rw [hl]
    exact hCadd hcone (hcoordC d0)
  · omega

open scoped Classical in
/-- A convolution of inputs bounded below in the ramified exponent is again
bounded below: only finitely many terms can occur at a given `(l, m)`. -/
theorem fourierInputConvolution_lower {D Λ J B R : Type*}
    [AddCommGroup Λ] [LinearOrder J] [Ring R] [Algebra ℂ R]
    (θ : J → ℤ) (coord : D → Λ)
    (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
    (vA : B × ℕ → (Λ × ℤ) → (J →₀ ℕ) → Polynomial R)
    {QW : AddSubmonoid Λ}
    (hvcone : ∀ (a : B × ℕ) (x : Λ × ℤ) (n : J →₀ ℕ), vA a x n ≠ 0 → x.1 ∈ QW)
    (hlow : ∀ (a : B × ℕ) (l : Λ) (m : J →₀ ℕ), ∃ low : ℤ, ∀ k < low, vA a (l, k) m = 0)
    (hbddZ : ∀ (l1 : Λ) (m : J →₀ ℕ), {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        l1 - coord t.1 ∈ QW}.Finite) :
    ∀ (l : Λ) (m : J →₀ ℕ), ∃ low : ℤ, ∀ k < low,
      (if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
        ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1, k) s.2.1.2))) = 0 := by
  intro l m
  have hlowst : ∀ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ), ∃ low : ℤ,
      ∀ k < low, vA (t.2.2.1.1, t.2.2.2) (l - coord t.1, k) (m - t.2.1) = 0 :=
    fun t => hlow _ _ _
  choose lowOf hlowOf using hlowst
  have hTrel : ∀ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 → t.2.1 ≤ m →
      l - coord t.1 ∈ QW → t ∈ (hbddZ l m).toFinset := by
    intro t hc hle hcone
    rw [Set.Finite.mem_toFinset]
    exact ⟨hc, hle, hcone⟩
  have hm0le : ∀ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}, s.2.1.1 ≤ m := by
    intro s j'
    show s.2.1.1 j' ≤ m j'
    have hmj : (s.2.1.1 + s.2.1.2) j' = m j' := by rw [s.2.2]
    rw [← hmj]
    show s.2.1.1 j' ≤ (s.2.1.1 + s.2.1.2) j'
    simp only [Finsupp.add_apply]
    exact Nat.le_add_right _ _
  have hterm0gen : ∀ (K : ℤ) (s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m})
      (q : (B × ℕ) × ℕ), ((p s.1 s.2.1.1 q.1).coeff q.2) •
        (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1, K) (m - s.2.1.1)) ≠ 0 →
      (s.1, s.2.1.1, q) ∈ (hbddZ l m).toFinset := by
    intro K s q hne
    have hc : ((p s.1 s.2.1.1 q.1).coeff q.2) ≠ 0 :=
      fun h0 => hne (by simp only [h0, zero_smul])
    have huzne : vA (q.1.1, q.2) (l - coord s.1, K) (m - s.2.1.1) ≠ 0 :=
      fun h0 => hne (by simp only [h0, mul_zero, smul_zero])
    exact hTrel (s.1, s.2.1.1, q) hc (hm0le s) (hvcone _ _ _ huzne)
  by_cases hT : (hbddZ l m).toFinset.Nonempty
  · refine ⟨(hbddZ l m).toFinset.inf' hT lowOf, fun K hK => ?_⟩
    have hKlt : ∀ t ∈ (hbddZ l m).toFinset, K < lowOf t :=
      fun t ht => lt_of_lt_of_le hK (Finset.inf'_le lowOf ht)
    have hterm0 : ∀ (s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) (q : (B × ℕ) × ℕ),
        ((p s.1 s.2.1.1 q.1).coeff q.2) •
          (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1, K) (m - s.2.1.1)) = 0 := by
      intro s q
      by_contra hne
      exact hne (by simp only [hlowOf (s.1, s.2.1.1, q) K (hKlt _ (hterm0gen K s q hne)),
        mul_zero, smul_zero])
    by_cases hodd : ∃ i, Odd (θ i) ∧ 1 < m i
    · exact ite_eq_left hodd
    · rw [ite_eq_right hodd]
      refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
      have hm2 : m - s.2.1.1 = s.2.1.2 := by
        ext j
        have hjm : (s.2.1.1 + s.2.1.2) j = m j := by rw [s.2.2]
        show m j - s.2.1.1 j = s.2.1.2 j
        have hj : s.2.1.1 j + s.2.1.2 j = m j := hjm
        omega
      rw [← hm2, finsum_eq_zero_of_forall_eq_zero (hterm0 s)]
      exact smul_zero _
  · refine ⟨0, fun K _ => ?_⟩
    have hterm0 : ∀ (s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) (q : (B × ℕ) × ℕ),
        ((p s.1 s.2.1.1 q.1).coeff q.2) •
          (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1, K) (m - s.2.1.1)) = 0 := by
      intro s q
      by_contra hne
      exact hT ⟨(s.1, s.2.1.1, q), hterm0gen K s q hne⟩
    by_cases hodd : ∃ i, Odd (θ i) ∧ 1 < m i
    · exact ite_eq_left hodd
    · rw [ite_eq_right hodd]
      refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
      have hm2 : m - s.2.1.1 = s.2.1.2 := by
        ext j
        have hjm : (s.2.1.1 + s.2.1.2) j = m j := by rw [s.2.2]
        show m j - s.2.1.1 j = s.2.1.2 j
        have hj : s.2.1.1 j + s.2.1.2 j = m j := hjm
        omega
      rw [← hm2, finsum_eq_zero_of_forall_eq_zero (hterm0 s)]
      exact smul_zero _

end HodgeAtoms
