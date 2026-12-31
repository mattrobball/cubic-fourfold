module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_tests
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
namespace HodgeAtoms

/-- At a nilpotent variable, a shifted polynomial evaluates as a finite sum with the coefficients on the right. -/
theorem bigJFixed_poly_pull {R D : Type} [Ring R] [Ring D]
    (φ : Polynomial R →+* D) (ψ : R →+* D)
    (hc : ∀ x, φ (Polynomial.C x) = ψ x) (l : D) (hl : φ Polynomial.X = l)
    (s : ℕ) (hzero : l ^ (s+1) = 0) (P : Polynomial R) (i : ℕ) :
    l ^ i * φ P = ∑ j : Fin (s+1), l ^ j.val * ψ ((Polynomial.X ^ i * P).coeff j.val) := by
  set Q : Polynomial R := Polynomial.X ^ i * P with hQdef
  set M : ℕ := max (Q.natDegree + 1) (s + 1) with hMdef
  have hMnat : Q.natDegree < M := by
    rw [hMdef]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hMs : s + 1 ≤ M := by
    rw [hMdef]
    exact Nat.le_max_right _ _
  have hcomm : ∀ (a : R) (k : ℕ), ψ a * l ^ k = l ^ k * ψ a := by
    intro a k
    have h1 : ψ a * l ^ k = φ (Polynomial.C a * Polynomial.X ^ k) := by
      rw [map_mul, hc, map_pow, hl]
    have h2 : l ^ k * ψ a = φ (Polynomial.X ^ k * Polynomial.C a) := by
      rw [map_mul, hc, map_pow, hl]
    rw [h1, h2, Polynomial.X_pow_mul]
  have hexp : Q = ∑ k ∈ Finset.range M, Polynomial.C (Q.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' Q hMnat
  have hφQ : φ Q = ∑ k ∈ Finset.range M, l ^ k * ψ (Q.coeff k) := by
    conv_lhs => rw [hexp, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, hc, map_pow, hl]
    exact hcomm _ _
  have hleft : l ^ i * φ P = φ Q := by
    rw [hQdef, map_mul, map_pow, hl]
  have hshrink : (∑ k ∈ Finset.range (s + 1), l ^ k * ψ (Q.coeff k))
      = ∑ k ∈ Finset.range M, l ^ k * ψ (Q.coeff k) := by
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hMs)
    · intro k _ hknot
      have hnotlt : ¬ k < s + 1 := fun h => hknot (Finset.mem_range.mpr h)
      have hk : s + 1 ≤ k := by omega
      have hlpow : l ^ k = 0 := pow_eq_zero_of_le hk hzero
      rw [hlpow, zero_mul]
  rw [hleft, hφQ, ← hshrink]
  rw [Fin.sum_univ_eq_sum_range (fun k => l ^ k * ψ (Q.coeff k)) (s + 1)]

end HodgeAtoms
