module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.flow_uniqueness

import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- The polynomials with coefficients in the parts of a parity structure form a parity structure. -/
theorem IsSuperParity.polynomial {S : Type*} [Ring S] {P : ZMod 2 → AddSubgroup S}
    (hP : IsSuperParity P) (P' : ZMod 2 → AddSubgroup (Polynomial S))
    (hP' : ∀ a f, f ∈ P' a ↔ ∀ n, f.coeff n ∈ P a) : IsSuperParity P' where
  one_mem := by
    rw [hP']
    intro n
    rw [Polynomial.coeff_one]
    split_ifs
    · exact hP.one_mem
    · exact zero_mem _
  mul_mem a b x y hx hy := by
    rw [hP'] at *
    intro n
    rw [Polynomial.coeff_mul]
    exact sum_mem fun i _ => hP.mul_mem _ _ _ _ (hx _) (hy _)
  comm a b x y hx hy := by
    rw [superCommute_iff]
    rw [hP'] at hx hy
    ext n
    rw [Polynomial.coeff_smul, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.smul_sum]
    refine Finset.Nat.sum_antidiagonal_swap.symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (superCommute_iff _ _ _ _).mp (hP.comm a b _ _ (hx i.2) (hy i.1))
    exact h

variable {S : Type*} [Ring S] [Algebra ℂ S] {I : Type*} [Fintype I] {B : ℕ} {dg : I → ℤ}
  {P : ZMod 2 → AddSubgroup (Polynomial S)}

/-- A solution of the linear flow over a polynomial ring has the series of word sums as its negative
modes, if this holds at the origin. -/
theorem negative_modes_eq_wordSeries (hP : IsSuperParity P)
    (hDP : ∀ a x, x ∈ P a → Polynomial.derivative x ∈ P a)
    (N : ℕ) (p : ℕ → I → I → Polynomial S) (hpN : ∀ j a b, N < j → p j a b = 0)
    (hpc : ∀ j a b s, p j a b * s = s * p j a b) (hp0 : ∀ j a b, p j a b ∈ P 0)
    (hpp : ∀ j a b, p j a b ≠ 0 → (dg a : ZMod 2) = dg b)
    (e : I → Polynomial S) (hec : ∀ b s, e b * s = s * e b)
    (heD : ∀ b, Polynomial.derivative (e b) = 0)
    (heP : ∀ b, e b ∈ P (dg b)) (hee : ∀ b, e b ≠ 0 → (dg b : ZMod 2) = 0)
    (K : ℤ → I → Polynomial S) (hKP : ∀ k a, K k a ∈ P (dg a))
    (hDK : ∀ k a, Polynomial.derivative (K k a) =
      -∑ j ∈ Finset.range (N + 1), ∑ b, p j a b * K (k + 1 - (j : ℤ)) b)
    (C : ∀ m, (Fin m → Fin B × I) → ℕ × I → Polynomial S)
    (hCc : ∀ m w o s, C m w o * s = s * C m w o)
    (hsym : ∀ m o, IsSuperSymmetric (fun l : Fin B × I => dg l.2) fun w => C m w o)
    (hCp : ∀ m w o, C m w o ≠ 0 →
      (Odd (oddCount ((fun l : Fin B × I => dg l.2) ∘ w)) ↔ Odd (dg o.2)))
    (hB : 0 < B) (hCB : ∀ m (w : Fin m → Fin B × I) o r, B ≤ ((w r).1 : ℕ) + 1 → C m w o = 0)
    (τ : Fin B × I → Polynomial S)
    (hτ : ∀ l, τ l = ((-1 : ℤ) ^ (l.1 : ℕ)) •
      (K ((l.1 : ℕ) : ℤ) l.2 - if (l.1 : ℕ) = 1 then e l.2 else 0))
    (L : ℕ) (hL : 1 ≤ L) (hnil : ∀ l : List (Fin B × I), L ≤ l.length → (l.map τ).prod = 0)
    (hflow : ∀ m, m ≤ L → ∀ w o, Polynomial.derivative (C m w o) =
      -(∑ l : Fin B × I, (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • ∑ b, p l.1 l.2 b * e b) *
        C (m + 1) (Fin.cons l w) o) +
      (∑ r, ∑ a : Fin B × I, (if ((w r).1 : ℕ) ≤ a.1 + 1 then
        ((-1 : ℤ) ^ ((a.1 : ℕ) + (w r).1)) • p (a.1 + 1 - (w r).1) a.2 (w r).2 else 0) *
          C m (Function.update w r a) o) +
      (∑ i ∈ Finset.range (N + 1) ×ˢ Finset.univ,
        (if o.1 = 0 ∧ i.1 = 0 then 0 else -p i.1 o.2 i.2) * C m w (o.1 + i.1 - 1, i.2)) -
      (∑ Y : Finset (Fin m),
        ((-1 : ℤ) ^ inversionCount ((fun l : Fin B × I => dg l.2) ∘ w) Y Yᶜ) •
          ∑ l : Fin B × I, (∑ x ∈ Finset.range N ×ˢ Finset.univ,
            (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • p (l.1 + 2 + x.1) l.2 x.2) *
              C Y.card (fun i => w (Y.orderEmbOfFin rfl i)) x) *
            C (Yᶜ.card + 1) (Fin.cons l fun i => w (Yᶜ.orderEmbOfFin rfl i)) o) +
      ∑ r : Fin m, if m = 1 then
        (if ((w r).1 : ℕ) = 0 ∧ o.1 = 0 then -p 0 o.2 (w r).2 else 0) else 0)
    (h0 : ∀ o : ℕ × I, (K (-(o.1 : ℤ) - 1) o.2).coeff 0 =
      (wordSeries (fun l : Fin B × I => dg l.2) L (fun m w => C m w o) τ).coeff 0)
    (o : ℕ × I) :
    K (-(o.1 : ℤ) - 1) o.2 =
      wordSeries (fun l : Fin B × I => dg l.2) L (fun m w => C m w o) τ := by
  have key := eq_zero_of_derivative_vanishing
    (fun o : ℕ × I => K (-(o.1 : ℤ) - 1) o.2 -
      wordSeries (fun l : Fin B × I => dg l.2) L (fun m w => C m w o) τ) _
    (fun o => by rw [Polynomial.coeff_sub, h0, sub_self])
    (fun o => derivation_mode_difference hP
      ((Polynomial.derivative : Polynomial S →ₗ[S] Polynomial S).restrictScalars ℂ)
      (fun x y => Polynomial.derivative_mul) hDP N p hpN hpc hp0 hpp e hec heD heP hee K hKP hDK C
      hCc hsym hCp hB hCB τ hτ L hL hnil _ (fun _ => rfl) _ (fun _ _ => rfl) _
      (fun _ _ _ => rfl) _ (fun _ _ => rfl) _ (fun _ _ => rfl) hflow _ (fun _ => rfl) o)
    (fun n hn o => ?_) o
  · exact sub_eq_zero.mp key
  · let Z : Submodule ℂ (Polynomial S) :=
      { carrier := {f | ∀ i ≤ n, f.coeff i = 0}
        zero_mem' := fun i _ => Polynomial.coeff_zero i
        add_mem' := fun ha hb i hi => by rw [Polynomial.coeff_add, ha i hi, hb i hi, add_zero]
        smul_mem' := fun c f hf i hi => by rw [Polynomial.coeff_smul, hf i hi, smul_zero] }
    have hZl : ∀ x ∈ Z, ∀ y, x * y ∈ Z := fun x hx y => coeff_mul_eq_zero_of_left hx y
    have hZr : ∀ x y, y ∈ Z → x * y ∈ Z := fun x y hy => coeff_mul_eq_zero_of_right x hy
    have hE : ∀ o : ℕ × I, K (-(o.1 : ℤ) - 1) o.2 -
      wordSeries (fun l : Fin B × I => dg l.2) L (fun m w => C m w o) τ ∈ Z := fun o => hn o
    refine (?_ : _ ∈ Z) n le_rfl
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => hZr _ _ (hE (_, _)))
      (wordSeriesInsert_mem Z hZl _ _ _ _ fun l => zsmul_mem (Submodule.sum_mem _ fun x _ =>
        hZr _ _ (hE x)) _)

end HodgeAtoms.QRR
