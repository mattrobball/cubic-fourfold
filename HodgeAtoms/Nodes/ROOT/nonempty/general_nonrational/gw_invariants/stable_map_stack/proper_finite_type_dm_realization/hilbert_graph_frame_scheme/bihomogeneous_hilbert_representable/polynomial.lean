module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Combinatorics.Nullstellensatz

public section

namespace HodgeAtoms.BihomogeneousHilbert

/-- Two polynomials in two variables of total degree at most `N` which agree on the grid
`{0, …, N}²` are equal. -/
theorem mvPolynomial_eq_of_grid (N : ℕ) (P Q : MvPolynomial (Fin 2) ℚ)
    (hP : P.totalDegree ≤ N) (hQ : Q.totalDegree ≤ N)
    (h : ∀ a b : ℕ, a ≤ N → b ≤ N →
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    P = Q := by
  classical
  rw [← sub_eq_zero]
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (P - Q)
    (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → ℚ)) (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le hP hQ)))
  · obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp (hx 0)
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp (hx 1)
    have hxv : x = ![(a : ℚ), (b : ℚ)] := by
      funext i
      fin_cases i
      · exact hax.symm
      · exact hbx.symm
    rw [map_sub, sub_eq_zero, hxv]
    exact h a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))

/-- Two polynomials in two variables which agree at all pairs of natural numbers are equal. -/
theorem mvPolynomial_eq_of_nat (P Q : MvPolynomial (Fin 2) ℚ)
    (h : ∀ a b : ℕ,
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    P = Q :=
  mvPolynomial_eq_of_grid (max P.totalDegree Q.totalDegree) P Q (le_max_left _ _)
    (le_max_right _ _) fun a b _ _ => h a b

/-- If at every point the values `φ a b` come from a polynomial of total degree at most `N`,
then the points where that polynomial is a given one form a clopen set. -/
theorem isClopen_setOf_eval_eq {H : Type*} [TopologicalSpace H] (φ : ℕ → ℕ → H → ℤ)
    (hφ : ∀ a b, IsLocallyConstant (φ a b)) (N : ℕ)
    (hQ : ∀ x, ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ N ∧
      ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q = (φ a b x : ℚ))
    (poly : MvPolynomial (Fin 2) ℚ) :
    IsClopen {x | ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] poly = (φ a b x : ℚ)} := by
  by_cases hdeg : poly.totalDegree ≤ N
  · have hset : {x | ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] poly = (φ a b x : ℚ)} =
        ⋂ a ∈ Finset.range (N + 1), ⋂ b ∈ Finset.range (N + 1),
          (φ a b) ⁻¹' {z : ℤ | MvPolynomial.eval ![(a : ℚ), (b : ℚ)] poly = (z : ℚ)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_range]
      refine ⟨fun h a _ b _ => h a b, fun h a b => ?_⟩
      obtain ⟨Q, hQdeg, hQv⟩ := hQ x
      have : poly = Q := mvPolynomial_eq_of_grid N poly Q hdeg hQdeg fun a b ha hb => by
        rw [h a (Nat.lt_succ_of_le ha) b (Nat.lt_succ_of_le hb), hQv]
      rw [this, hQv]
    rw [hset]
    refine isClopen_biInter_finset fun a _ => isClopen_biInter_finset fun b _ => ?_
    exact ⟨⟨hφ a b {z : ℤ | MvPolynomial.eval ![(a : ℚ), (b : ℚ)] poly = (z : ℚ)}ᶜ⟩, hφ a b _⟩
  · have hset : {x | ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] poly = (φ a b x : ℚ)} =
        ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => hdeg ?_
      obtain ⟨Q, hQdeg, hQv⟩ := hQ x
      have : poly = Q := mvPolynomial_eq_of_nat poly Q fun a b => by rw [hx a b, hQv]
      rw [this]
      exact hQdeg
    rw [hset]
    exact isClopen_empty

end HodgeAtoms.BihomogeneousHilbert
