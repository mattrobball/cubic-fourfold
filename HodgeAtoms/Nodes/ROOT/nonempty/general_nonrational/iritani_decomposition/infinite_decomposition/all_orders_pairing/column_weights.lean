module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api

/-!
The weight condition on a positive loop module, read on the coordinates of its coefficients in a
homogeneous basis.
-/

public section

open scoped DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- If a coefficient of a homogeneous member of a positive loop module is a nonzero integer
multiple of a combination of linearly independent homogeneous classes, then every class that
occurs satisfies the weight condition. -/
theorem weight_of_coordinate_ne_zero {F L J : Type} [TopologicalSpace F]
    {allowed : L × ℤ → Prop} {weight : L × ℤ → ℤ} {bulk : J → ℤ} {w : ℤ}
    {v : (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    (hv : v ∈ fourierTargetPositivePiece F L J allowed weight bulk w)
    {K : Type} [Fintype K] (b : K → OrdinaryCohomologyRing F ℂ) (hlin : LinearIndependent ℂ b)
    (deg : K → ℕ) (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α) (c : K → ℂ) (s : ℤ)
    (hs : s ≠ 0) (l : L × ℤ) (m : J →₀ ℕ) (z : ℕ)
    (h : (v l m).coeff z = s • ∑ i, c i • b i) (i : K) (hi : c i ≠ 0) :
    weight l + m.sum (fun j e => (e : ℤ) * bulk j) + 2 * (z : ℤ) + deg i = w := by
  classical
  refine (mem_fourierTargetPositivePiece_iff.1 hv).2.2 l m z (deg i) fun h0 => hi ?_
  choose α hα using hb
  have hcomp : ∀ j, (b j) (deg i) = if deg j = deg i then (b j) (deg i) else 0 := by
    intro j
    split_ifs with hj
    · rfl
    · rw [hα j]
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)
  have hsum : (∑ j, (if deg j = deg i then c j else 0) • b j) = 0 := by
    refine DFinsupp.ext fun n => ?_
    rw [DFinsupp.finsetSum_apply]
    by_cases hn : n = deg i
    · subst hn
      have h1 : s • ∑ j, c j • (b j) (deg i) = 0 := by
        have h2 := h0
        rw [h, DirectSum.smul_apply, DFinsupp.finsetSum_apply] at h2
        exact h2
      rw [← Int.cast_smul_eq_zsmul ℂ] at h1
      have h3 := (smul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 hs)
      refine Eq.trans ?_ h3
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [DirectSum.smul_apply]
      split_ifs with hj
      · rfl
      · rw [hcomp j, if_neg hj, smul_zero, smul_zero]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [DirectSum.smul_apply]
      split_ifs with hj
      · rw [hα j, DirectSum.of_eq_of_ne _ _ _ (fun h => hn (h.trans hj)), smul_zero]
      · rw [zero_smul]
  have h4 := Fintype.linearIndependent_iff.1 hlin _ hsum i
  simpa using h4

end HodgeAtoms.BlowupCoefficientRings
