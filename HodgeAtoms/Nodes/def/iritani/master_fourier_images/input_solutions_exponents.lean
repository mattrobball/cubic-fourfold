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
/-- A nonzero convolution value has an exponent which is a curve-class
exponent occurring in `p` plus an element of the cone `C` containing the
supports of the factor inputs. -/
theorem fourierInputConvolution_exponents {D Λ J B R : Type*} {β : ℕ → Type*}
    [AddCommGroup Λ] [LinearOrder J] [Ring R] [Algebra ℂ R] [∀ n, Zero (β n)]
    (θ : J → ℤ) (coord : D → Λ)
    (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
    (vA : B × ℕ → Λ → (J →₀ ℕ) → Polynomial R) (ev : R → (n : ℕ) → β n)
    (hev : ∀ (x : R), (∀ n, ev x n = 0) → x = 0)
    {C : Set Λ}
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
    (hvcone : ∀ (b : B) (n0 : ℕ) (x : Λ) (m : J →₀ ℕ) (K n : ℕ),
      ev ((vA (b, n0) x m).coeff K) n ≠ 0 → x ∈ C) :
    ∀ (l : Λ) (m : J →₀ ℕ),
      (if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
        ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1) s.2.1.2))) ≠ 0 →
      ∃ (d0 : D) (m0 : J →₀ ℕ), m0 ≤ m ∧ p d0 m0 ≠ 0 ∧ l - coord d0 ∈ C := by
  intro l m hne
  obtain ⟨K, hK⟩ : ∃ K, ((if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1) s.2.1.2))).coeff K) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Polynomial.ext fun k => by rw [hcon k, Polynomial.coeff_zero])
  obtain ⟨n, hn⟩ : ∃ n, ev ((if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - coord s.1) s.2.1.2))).coeff K) n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hK (hev _ hcon)
  obtain ⟨d0, m0, b, k0, n0, hc, hle, -, hcomp, -⟩ := hx l m K n hn
  refine ⟨d0, m0, hle, ?_, hvcone b n0 (l - coord d0) (m - m0) (K - k0) n hcomp⟩
  intro hp0
  rw [hp0] at hc
  simp at hc

end HodgeAtoms
