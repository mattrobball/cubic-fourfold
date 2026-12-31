module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.convolution_value
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.finsum_prod

public section

namespace HodgeAtoms

open scoped Classical in
/-- The convolution value is additive in the input: for an input built from finitely many inputs
`pc i` by the pointwise formula `p (a, n) = ∑ i, C ((c i).coeff n) * r i a`, under the finite
support hypotheses for the inner sums and for the outer curve-class sums of the summands, the
value of `p` is the sum of the values of the `pc i`. -/
@[blueprint "master_fourier_homogeneous_input_linear_sum"]
theorem masterFourierHomogeneousInput_linear_sum {L D I J ιi H : Type} [AddCommGroup L]
    [LinearOrder J] [Ring H] [Algebra ℂ H] [Fintype ιi] (bulk : J → ℤ) (coord : D → L)
    (f : I × ℕ → L → (J →₀ ℕ) → Polynomial H) (r : ιi → I →₀ Polynomial ℂ)
    (c : ιi → D → (J →₀ ℕ) → Polynomial ℂ)
    (pc : ιi → D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hpc : ∀ i d m a n, pc i d m (a, n) = Polynomial.C ((c i d m).coeff n) * r i a)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hp : ∀ d m a n, p d m (a, n) = ∑ i, Polynomial.C ((c i d m).coeff n) * r i a)
    (hfin_i : ∀ i d m1 l2 m2, Function.HasFiniteSupport
      (fun q : (I × ℕ) × ℕ => ((pc i d m1 q.1).coeff q.2) •
        ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) l2 m2)))
    (hfin_si : ∀ i l m, Function.HasFiniteSupport
      (fun s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m} =>
        ∑ᶠ q : (I × ℕ) × ℕ, ((pc i s.1 s.2.1.1 q.1).coeff q.2) •
          ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) (l - coord s.1) s.2.1.2))) :
    ∀ l m, FourierConvolutionValue bulk coord f p l m =
      ∑ i, FourierConvolutionValue bulk coord f (pc i) l m := by
  intro l m
  rw [fourierConvolutionValue_def]
  by_cases hbad : ∃ j, Odd (bulk j) ∧ 1 < m j
  · rw [if_pos hbad]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [fourierConvolutionValue_def, if_pos hbad]
  · rw [if_neg hbad]
    have hcoeff : ∀ (d : D) (m1 : J →₀ ℕ) (q : (I × ℕ) × ℕ),
        ((p d m1 q.1).coeff q.2) = ∑ i, ((pc i d m1 q.1).coeff q.2) := by
      intro d m1 ⟨⟨a, n⟩, k⟩
      rw [hp d m1 a n]
      simp [hpc, Polynomial.coeff_sum]
    have hinner : ∀ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (∑ᶠ q : (I × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
          ((Polynomial.X : Polynomial H) ^ q.1.2 *
            f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) =
          ∑ i, ∑ᶠ q : (I × ℕ) × ℕ, ((pc i s.1 s.2.1.1 q.1).coeff q.2) •
            ((Polynomial.X : Polynomial H) ^ q.1.2 *
              f (q.1.1, q.2) (l - coord s.1) s.2.1.2) := by
      intro s
      rw [← finsum_sum_comm Finset.univ
        (fun (q : (I × ℕ) × ℕ) (i : ιi) => ((pc i s.1 s.2.1.1 q.1).coeff q.2) •
          ((Polynomial.X : Polynomial H) ^ q.1.2 *
            f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) (fun i _ =>
          hfin_i i s.1 s.2.1.1 (l - coord s.1) s.2.1.2)]
      apply finsum_congr
      intro q
      rw [hcoeff s.1 s.2.1.1 q, Finset.sum_smul]
    have hfin_outer : ∀ i ∈ (Finset.univ : Finset ιi), Function.HasFiniteSupport
        (fun s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m} =>
          (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (I × ℕ) × ℕ, ((pc i s.1 s.2.1.1 q.1).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 *
                f (q.1.1, q.2) (l - coord s.1) s.2.1.2))) := by
      intro i _
      apply Set.Finite.subset (hfin_si i l m)
      intro s hs
      rw [Function.mem_support] at hs ⊢
      intro hzero
      rw [hzero, smul_zero] at hs
      exact hs rfl
    have hRHS : (∑ i, FourierConvolutionValue bulk coord f (pc i) l m) =
        ∑ i, ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (I × ℕ) × ℕ, ((pc i s.1 s.2.1.1 q.1).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 *
                f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [fourierConvolutionValue_def, if_neg hbad]
    rw [hRHS]
    calc (∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (I × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 *
                f (q.1.1, q.2) (l - coord s.1) s.2.1.2)))
        = ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
            ∑ i, (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
              (∑ᶠ q : (I × ℕ) × ℕ, ((pc i s.1 s.2.1.1 q.1).coeff q.2) •
                ((Polynomial.X : Polynomial H) ^ q.1.2 *
                  f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) := by
          apply finsum_congr
          intro s
          rw [hinner s, Finset.smul_sum]
      _ = ∑ i, ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
            (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
              (∑ᶠ q : (I × ℕ) × ℕ, ((pc i s.1 s.2.1.1 q.1).coeff q.2) •
                ((Polynomial.X : Polynomial H) ^ q.1.2 *
                  f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) :=
          finsum_sum_comm Finset.univ _ hfin_outer

end HodgeAtoms
