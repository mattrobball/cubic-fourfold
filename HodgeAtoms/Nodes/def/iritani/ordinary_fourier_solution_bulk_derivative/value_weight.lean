module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.weight
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped Classical

namespace HodgeAtoms

section

variable {L J I D : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I]
    (θ : J → ℤ) (wtL : L →+ ℤ)

/-- The weight of an exponent: the weight of its Novikov part plus the weighted degree of its bulk
monomial. -/
private def bulkWeight : ((L × ℕ) × (J →₀ ℕ)) →+ ℤ where
  toFun s := wtL s.1.1 + s.2.sum fun j n => (n : ℤ) * θ j
  map_zero' := by
    show wtL 0 + (0 : J →₀ ℕ).sum (fun j n => (n : ℤ) * θ j) = 0
    rw [map_zero, Finsupp.sum_zero_index, add_zero]
  map_add' s t := by
    show wtL (s.1.1 + t.1.1) + (s.2 + t.2).sum (fun j n => (n : ℤ) * θ j) =
      (wtL s.1.1 + s.2.sum fun j n => (n : ℤ) * θ j) +
        (wtL t.1.1 + t.2.sum fun j n => (n : ℤ) * θ j)
    rw [map_add, Finsupp.sum_add_index' (fun j => by rw [Nat.cast_zero, zero_mul])
      fun j n n' => by rw [Nat.cast_add, add_mul]]
    ring

/-- The left derivative lowers the weight by the degree of the variable. -/
private theorem bulkFamilyDeriv_weight (a : J) (F : L × (J →₀ ℕ) → ℂ) (r : ℤ)
    (hF : ∀ s, F s ≠ 0 → wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) = r) (s : L × (J →₀ ℕ))
    (hs : bulkFamilyDeriv θ a F s ≠ 0) :
    wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) = r - θ a := by
  rw [bulkFamilyDeriv_def] at hs
  have h1 : wtL s.1 + ((s.2 + Finsupp.single a 1).sum fun j n => (n : ℤ) * θ j) = r :=
    hF _ (right_ne_zero_of_mul hs)
  rw [Finsupp.sum_add_index' (fun j => by rw [Nat.cast_zero, zero_mul])
    (fun j n n' => by rw [Nat.cast_add, add_mul]),
    Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul] at h1
  linarith

variable (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

private theorem bulkLift_hasWeight (c : J →₀ ℕ) (n : ℕ) (F : L × (J →₀ ℕ) → ℂ) (r : ℤ)
    (hF : ∀ s, F s ≠ 0 → wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) = r) :
    (bulkLift θ A hA c n F).HasWeight (bulkWeight θ wtL) r := by
  rw [TwistSeries.hasWeight_iff]
  intro s hs
  refine hF (s.1.1, s.2) fun h0 => hs ?_
  rw [bulkLift_coeff, h0, ite_self]

variable [Zero D] (e : D → L) (χ : D → ℂ)

private theorem bulkClassMonomial_hasWeight [Fintype I] (c : J →₀ ℕ) (x : I → L × (J →₀ ℕ) → ℂ)
    (r : I → ℤ)
    (hx : ∀ i s, x i s ≠ 0 → wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) = r i)
    (p : D × (I →₀ ℕ)) :
    (bulkClassMonomial θ A hA c e χ x p).HasWeight (bulkWeight θ wtL)
      (wtL (e p.1) + p.2.sum fun i n => (n : ℤ) * r i) := by
  rw [bulkClassMonomial_def]
  refine TwistSeries.HasWeight.mul ?_
    (TwistSeries.HasWeight.superMonomial r _ (fun i => bulkLift_hasWeight θ wtL A hA c 0 _ _ (hx i))
      p.2)
  rw [TwistSeries.hasWeight_iff]
  intro s hs
  rw [bulkClass_coeff_ne_zero θ A hA c e χ p.1 s hs]
  show wtL (e p.1) + (0 : J →₀ ℕ).sum (fun j n => (n : ℤ) * θ j) = wtL (e p.1)
  rw [Finsupp.sum_zero_index, add_zero]

/-- The weight of the new value. If the letters `x i` have weight `2 - g i`, the values `w k t` have
weight `- g t - 2 k` and the structure constants satisfy the dimension formula, then the new values
in loop degree `k` with label `o` have weight `2 - θ a - g o - 2 k`. -/
theorem bulkValueFamily_weight [Fintype I] (a : J) (x : I → L × (J →₀ ℕ) → ℂ)
    (w : ℕ → I → L × (J →₀ ℕ) → ℂ) (Q : I → I → D × (I →₀ ℕ) → I → ℂ) (g : I → ℤ)
    (hx : ∀ i s, x i s ≠ 0 → wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) = 2 - g i)
    (hw : ∀ k t s, w k t s ≠ 0 →
      wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) = - g t - 2 * (k : ℤ))
    (hQ : ∀ i t d P o, Q i t (d, P) o ≠ 0 →
      g o + wtL (e d) = g i + g t + P.sum fun j n => (n : ℤ) * (g j - 2))
    (k : ℕ) (o : I) (s : L × (J →₀ ℕ))
    (hs : bulkValueFamily θ A hA a e χ x w Q k o s ≠ 0) :
    wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) = 2 - θ a - g o - 2 * (k : ℤ) := by
  rw [bulkValueFamily_def, bulkValueSeries_def, TwistSeries.coeff_add] at hs
  by_cases h2 : (bulkProductSeries θ A hA a e χ x w Q k o).coeff ((s.1, 1), s.2) = 0
  · rw [h2, add_zero] at hs
    have hk : k ≠ 0 := by
      intro hk
      rw [if_pos hk, TwistSeries.coeff_zero] at hs
      exact hs rfl
    rw [if_neg hk] at hs
    have h3 := (TwistSeries.hasWeight_iff _ _ _).mp (bulkLift_hasWeight θ wtL A hA
      (Finsupp.single a 1) 1 _ _ (bulkFamilyDeriv_weight θ wtL a (w (k - 1) o) _ (hw (k - 1) o)))
      _ hs
    have h4 : wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) =
        - g o - 2 * ((k - 1 : ℕ) : ℤ) - θ a := h3
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one] at h4
    linarith
  · rw [bulkProductSeries_coeff] at h2
    obtain ⟨⟨t, j, d, P⟩, hq⟩ := TauCeti.exists_ne_zero_of_finsum_ne_zero h2
    have h3 := hQ j t d P o (left_ne_zero_of_mul hq)
    have hu := bulkLift_hasWeight θ wtL A hA (Finsupp.single a 1) 0
      (fun s => (bulkDerivSign θ a s.2 : ℂ) * w k t s) (- g t - 2 * (k : ℤ))
      fun s hs => hw k t s (right_ne_zero_of_mul hs)
    have hdx := bulkLift_hasWeight θ wtL A hA (Finsupp.single a 1) 1 _ _
      (bulkFamilyDeriv_weight θ wtL a (x j) _ (hx j))
    have hX := bulkClassMonomial_hasWeight θ wtL A hA e χ (Finsupp.single a 1) x
      (fun i => 2 - g i) hx (d, P)
    have h4 : wtL s.1 + (s.2.sum fun j n => (n : ℤ) * θ j) =
        - g t - 2 * (k : ℤ) + (2 - g j - θ a) +
          (wtL (e d) + P.sum fun i n => (n : ℤ) * (2 - g i)) :=
      (TwistSeries.hasWeight_iff _ _ _).mp ((hu.mul hdx).mul hX) _ (right_ne_zero_of_mul hq)
    have h5 : (P.sum fun i n => (n : ℤ) * (2 - g i)) = - P.sum fun i n => (n : ℤ) * (g i - 2) := by
      rw [← Finsupp.sum_neg]
      exact Finsupp.sum_congr fun i _ => by ring
    rw [h5] at h4
    linarith

end

end HodgeAtoms
