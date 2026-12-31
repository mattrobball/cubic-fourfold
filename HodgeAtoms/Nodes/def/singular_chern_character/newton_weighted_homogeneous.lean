module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

public section

open MvPolynomial

namespace HodgeAtoms

/-- The Newton polynomial `s_m` in `n` variables is weighted homogeneous of weight `m`, where the
variable `j : Fin n` (which stands for the elementary symmetric polynomial `e_{j+1}`) has weight
`j + 1`. -/
@[blueprint "newton_polynomial_weighted_homogeneous"]
theorem newtonMvPolynomial_isWeightedHomogeneous (R : Type*) [CommRing R] (n m : ℕ) :
    IsWeightedHomogeneous (fun j : Fin n => (j : ℕ) + 1) (TauCeti.newtonMvPolynomial R n m) m := by
  classical
  let w : Fin n → ℕ := fun j => (j : ℕ) + 1
  let e : ℕ → MvPolynomial (Fin n) R := fun a =>
    if a = 0 then 1 else if h : a - 1 < n then X ⟨a - 1, h⟩ else 0
  have he : ∀ a, aeval (fun j : Fin n => esymm (Fin n) R (j + 1)) (e a) = esymm (Fin n) R a := by
    intro a
    simp only [e]
    split_ifs with h0 h1
    · subst h0; simp
    · simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
    · rw [map_zero, esymm, Finset.powersetCard_eq_empty.2 (by simp; omega), Finset.sum_empty]
  have heh : ∀ a, IsWeightedHomogeneous w (e a) a := by
    intro a
    simp only [e]
    split_ifs with h0 h1
    · subst h0; exact isWeightedHomogeneous_one R w
    · have := isWeightedHomogeneous_X R w ⟨a - 1, h1⟩
      simpa [w, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)] using this
    · exact isWeightedHomogeneous_zero R w a
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [TauCeti.newtonMvPolynomial_zero_right]
      simpa using isWeightedHomogeneous_C w (n : R)
    · have hN : TauCeti.newtonMvPolynomial R n m =
          C ((-1) ^ (m + 1) * (m : R)) * e m -
            ∑ a ∈ Finset.antidiagonal m with a.1 ∈ Set.Ioo 0 m,
              C ((-1 : R) ^ a.1) * e a.1 * TauCeti.newtonMvPolynomial R n a.2 := by
        symm
        rw [TauCeti.eq_newtonMvPolynomial_iff, psum_eq_mul_esymm_sub_sum (Fin n) R m hm]
        simp [he, TauCeti.aeval_esymm_newtonMvPolynomial]
      rw [hN]
      refine IsWeightedHomogeneous.sub ((heh m).C_mul _)
        (IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_)
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.1 ha
      rw [Finset.mem_antidiagonal] at ha
      have hq := ih a.2 (by have := hlt.1; omega)
      rw [← ha]
      exact ((heh a.1).C_mul _).mul hq

end HodgeAtoms
