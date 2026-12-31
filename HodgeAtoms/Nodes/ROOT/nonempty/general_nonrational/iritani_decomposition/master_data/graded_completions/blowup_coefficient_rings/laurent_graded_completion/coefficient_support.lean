module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

/-!
The coefficients of an element of the graded Laurent completion vanish below some power of the
Laurent variable, and at each power only finitely many powers of `z` occur.
-/

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped DirectSum

/-- For an element of the graded Laurent completion over `ℂ`, in which `z` has degree `2` and the
Laurent variable has negative degree, all coefficients at sufficiently negative powers of the
Laurent variable vanish, and for each power of the Laurent variable only finitely many powers of
`z` have a nonzero coefficient. -/
theorem laurentCoefficient_support (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ x : laur.1,
      (∃ b : ℤ, ∀ k < b, ∀ z : ℕ,
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k x = 0) ∧
      ∀ k : ℤ, {z : ℕ |
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k x ≠ 0}.Finite := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro x
  let G := laur.2.2.2.1
  let p := laur.2.2.2.2
  let coeff : ℕ → ℤ → laur.1 →ₗ[ℂ] ℂ := LaurentCompletionPresentation.coefficient p
  change (∃ b : ℤ, ∀ k < b, ∀ z : ℕ, coeff z k x = 0) ∧
    ∀ k : ℤ, {z : ℕ | coeff z k x ≠ 0}.Finite
  have hzero : ∀ (w : ℤ) (y : G w) (z : ℕ) (k : ℤ), w ≠ (z : ℤ) * 2 + k * degA →
      coeff z k (y : laur.1) = 0 := by
    intro w y z k hne
    have h := p.coefficient_eq_zero z k w ((p.degreeEquiv w).symm y) hne
    rwa [LinearEquiv.apply_symm_apply] at h
  obtain ⟨c, hc⟩ := p.isInternal.2 x
  have hx : x = ∑ u ∈ c.support, (c u : laur.1) := by
    rw [← hc]
    conv_lhs => rw [← DirectSum.sum_support_of c]
    rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => DirectSum.coeAddMonoidHom_of G u (c u)
  have hsum : ∀ z k, coeff z k x = ∑ u ∈ c.support, coeff z k (c u : laur.1) := by
    intro z k
    conv_lhs => rw [hx]
    exact map_sum _ _ _
  constructor
  · refine ⟨-(∑ u ∈ c.support, |u|), fun k hk z => ?_⟩
    rw [hsum]
    refine Finset.sum_eq_zero fun u hu => hzero u (c u) z k ?_
    have h1 : |u| ≤ ∑ v ∈ c.support, |v| :=
      Finset.single_le_sum (f := fun v : ℤ => |v|) (fun v _ => abs_nonneg v) hu
    have h2 : u ≤ |u| := le_abs_self u
    have h3 : 0 ≤ |u| := abs_nonneg u
    have h4 : k + 1 ≤ -|u| := by omega
    have h5 : |u| + 1 ≤ k * degA := by nlinarith
    omega
  · intro k
    refine (c.support.image fun u => ((u - k * degA) / 2).toNat).finite_toSet.subset ?_
    intro z hz
    rw [Set.mem_setOf_eq, hsum] at hz
    obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have h1 : u = (z : ℤ) * 2 + k * degA := by
      by_contra h
      exact hne (hzero u (c u) z k h)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨u, hu, ?_⟩)
    omega

end HodgeAtoms
