module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Basic.Complex.Basic

public section

namespace HodgeAtoms

/-- Coefficient transfer between two graded Laurent completions of the same degrees: there
is an additive map `τ` reading the same Laurent coefficients in the second completion as the
given element has in the first. Built degreewise from `exists_coefficient_eq_of_forall_finite`
by the internal decomposition of the first completion. -/
theorem exists_coefficient_transfer {degA : ℤ} (hdegA : degA < 0)
    {K1 K2 : Type} [CommRing K1] [Algebra ℂ K1] [CommRing K2] [Algebra ℂ K2]
    {G1 : ℤ → Submodule ℂ K1} {G2 : ℤ → Submodule ℂ K2}
    (p1 : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K1 G1)
    (p2 : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K2 G2) :
    ∃ τ : K1 → K2, (∀ (g : K1) (j : ℕ) (k : ℤ),
      p2.coefficient j k (τ g) = p1.coefficient j k g) ∧
      ∀ g1 g2 : K1, τ (g1 + g2) = τ g1 + τ g2 := by
  classical
  have hzero1 : ∀ (w : ℤ) (y : G1 w) (j : ℕ) (k : ℤ),
      w ≠ (j : ℤ) * 2 + k * degA → p1.coefficient j k (y : K1) = 0 := by
    intro w y j k hne
    have h := p1.coefficient_eq_zero j k w ((p1.degreeEquiv w).symm y) hne
    rwa [LinearEquiv.apply_symm_apply] at h
  have hzero2 : ∀ (w : ℤ) (y : G2 w) (j : ℕ) (k : ℤ),
      w ≠ (j : ℤ) * 2 + k * degA → p2.coefficient j k (y : K2) = 0 := by
    intro w y j k hne
    have h := p2.coefficient_eq_zero j k w ((p2.degreeEquiv w).symm y) hne
    rwa [LinearEquiv.apply_symm_apply] at h
  have hKEY : ∀ (w : ℤ) (g : G1 w), ∃ x : G2 w, ∀ j k,
      p2.coefficient j k (x : K2) = p1.coefficient j k (g : K1) := by
    intro w g
    have hdeg : ∀ j k, p1.coefficient j k (g : K1) ≠ 0 → (j : ℤ) * 2 + k * degA = w := by
      intro j k hc
      by_contra hne
      exact hc (hzero1 w g j k (Ne.symm hne))
    exact exists_coefficient_eq_of_forall_finite p2 w
      (fun j k => p1.coefficient j k (g : K1)) hdeg
      (fun m => finite_pairs_of_degree_eq hdegA w _ hdeg m)
  choose τh hτh using hKEY
  letI : GradedAlgebra G1 :=
    { toDecomposition := p1.isInternal.chooseDecomposition
      one_mem := p1.one_mem
      mul_mem := fun {u v} _ _ hx hy => p1.mul_mem u v ⟨_, hx⟩ ⟨_, hy⟩ }
  let τ : K1 → K2 := fun g =>
    ∑ w ∈ (DirectSum.decompose G1 g).support, ((τh w (DirectSum.decompose G1 g w)) : K2)
  have hg : ∀ g : K1, (DirectSum.coeAddMonoidHom G1) (DirectSum.decompose G1 g) = g :=
    fun g => (DirectSum.decompose G1).left_inv g
  have hsum1 : ∀ (g : K1) (j : ℕ) (k : ℤ), p1.coefficient j k g =
      p1.coefficient j k (((DirectSum.decompose G1 g) ((j : ℤ) * 2 + k * degA)) : K1) := by
    intro g j k
    conv_lhs => rw [← hg g, ← DirectSum.sum_support_of (DirectSum.decompose G1 g)]
    rw [map_sum, map_sum, Finset.sum_eq_single ((j : ℤ) * 2 + k * degA)]
    · rw [DirectSum.coeAddMonoidHom_of]
    · intro w _ hw
      rw [DirectSum.coeAddMonoidHom_of]
      exact hzero1 w _ j k hw
    · intro hnot
      simp only [DFinsupp.notMem_support_iff.mp hnot, DirectSum.coeAddMonoidHom_of,
        ZeroMemClass.coe_zero, map_zero]
  have hchar : ∀ (g : K1) (j : ℕ) (k : ℤ),
      p2.coefficient j k (τ g) = p1.coefficient j k g := by
    intro g j k
    have h2 : p2.coefficient j k (τ g) =
        p2.coefficient j k ((τh ((j : ℤ) * 2 + k * degA)
          (DirectSum.decompose G1 g ((j : ℤ) * 2 + k * degA))) : K2) := by
      show p2.coefficient j k
        (∑ w ∈ (DirectSum.decompose G1 g).support,
          ((τh w (DirectSum.decompose G1 g w)) : K2)) = _
      rw [map_sum, Finset.sum_eq_single ((j : ℤ) * 2 + k * degA)]
      · intro w _ hw
        exact hzero2 w _ j k hw
      · intro hnot
        rw [DFinsupp.notMem_support_iff.mp hnot, hτh]
        simp
    rw [h2, hτh]
    exact (hsum1 g j k).symm
  refine ⟨τ, hchar, fun g1 g2 => ?_⟩
  apply eq_of_sub_eq_zero
  apply p2.eq_zero_of_coefficient
  intro j k
  rw [map_sub, hchar (g1 + g2) j k, map_add, map_add, hchar g1 j k, hchar g2 j k,
    sub_self]

end HodgeAtoms
