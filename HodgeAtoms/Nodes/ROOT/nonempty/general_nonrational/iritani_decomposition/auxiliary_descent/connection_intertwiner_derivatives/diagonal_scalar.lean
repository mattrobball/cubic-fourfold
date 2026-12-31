module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A scalar of a graded Laurent completion all of whose nonzero coefficients sit in one degree
belongs to that degree. -/
theorem laurent_mem_grading_of_coefficient
    {degA : ℤ} {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) (w : ℤ) (x : K0)
    (hx : ∀ j k, p.coefficient j k x ≠ 0 → (j : ℤ) * 2 + k * degA = w) :
    x ∈ G w := by
  classical
  letI : GradedAlgebra G :=
    { toDecomposition := p.isInternal.chooseDecomposition
      one_mem := p.one_mem
      mul_mem := fun {u v} _ _ hxu hyv => p.mul_mem u v ⟨_, hxu⟩ ⟨_, hyv⟩ }
  have hzero : ∀ (w' : ℤ) (y : G w') (j : ℕ) (k : ℤ),
      w' ≠ (j : ℤ) * 2 + k * degA → p.coefficient j k (y : K0) = 0 := by
    intro w' y j k hne
    have hh := p.coefficient_eq_zero j k w' ((p.degreeEquiv w').symm y) hne
    rwa [LinearEquiv.apply_symm_apply] at hh
  have hg : (DirectSum.coeAddMonoidHom G) (DirectSum.decompose G x) = x :=
    (DirectSum.decompose G).left_inv x
  have hpick : ∀ (j : ℕ) (k : ℤ),
      p.coefficient j k x =
        p.coefficient j k ((DirectSum.decompose G x ((j : ℤ) * 2 + k * degA)) : K0) := by
    intro j k
    conv_lhs => rw [← hg, ← DirectSum.sum_support_of (DirectSum.decompose G x)]
    rw [map_sum, map_sum, Finset.sum_eq_single ((j : ℤ) * 2 + k * degA)]
    · rw [DirectSum.coeAddMonoidHom_of]
    · intro w' _ hw'
      rw [DirectSum.coeAddMonoidHom_of]
      exact hzero w' _ j k hw'
    · intro hnot
      simp [DFinsupp.notMem_support_iff.mp hnot]
  have hcomp0 : ∀ w' : ℤ, w' ≠ w → ((DirectSum.decompose G x) w' : K0) = 0 := by
    intro w' hw'
    have h0 := p.eq_zero_of_mem_of_coefficient w' ((DirectSum.decompose G x) w') (by
      intro j k
      by_cases hdeg : (j : ℤ) * 2 + k * degA = w'
      · rw [← hdeg, ← hpick j k]
        by_contra hne
        exact hw' (hdeg.symm.trans (hx j k hne))
      · exact hzero w' _ j k (Ne.symm hdeg))
    exact congrArg Subtype.val h0
  have hxw : x = ((DirectSum.decompose G x) w : K0) := by
    calc x = (DirectSum.coeAddMonoidHom G) (DirectSum.decompose G x) := hg.symm
      _ = ∑ w' ∈ (DirectSum.decompose G x).support, ((DirectSum.decompose G x) w' : K0) := by
          conv_lhs => rw [← DirectSum.sum_support_of (DirectSum.decompose G x)]
          rw [map_sum]
          exact Finset.sum_congr rfl fun w' _ => DirectSum.coeAddMonoidHom_of _ _ _
      _ = ((DirectSum.decompose G x) w : K0) := by
          by_cases hw : w ∈ (DirectSum.decompose G x).support
          · exact Finset.sum_eq_single_of_mem w hw (fun w' _ hw' => hcomp0 w' hw')
          · rw [Finset.sum_eq_zero (fun w' hw' => hcomp0 w' (fun h => hw (h ▸ hw')))]
            have h0 : (DirectSum.decompose G x) w = 0 := DFinsupp.notMem_support_iff.mp hw
            exact (congrArg Subtype.val h0).symm
  rw [hxw]
  exact ((DirectSum.decompose G x) w).2

/-- A rule that multiplies every coefficient of a Laurent scalar by a number, realised on
each scalar, is a linear map preserving the grading. -/
theorem laurent_diagonal_scalar_map
    {degA : ℤ} {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G) (μ : ℕ → ℤ → ℂ)
    (h : ∀ f : K0, ∃ f' : K0, ∀ j k, p.coefficient j k f' = μ j k * p.coefficient j k f) :
    ∃ φ : K0 →ₗ[ℂ] K0, (∀ j k f, p.coefficient j k (φ f) = μ j k * p.coefficient j k f) ∧
      (∀ (w : ℤ) (f : K0), f ∈ G w → φ f ∈ G w) ∧
      (∀ f f' : K0, (∀ j k, p.coefficient j k f' = μ j k * p.coefficient j k f) → f' = φ f) := by
  choose φ' hφ' using h
  have hext : ∀ x y : K0, (∀ j k, p.coefficient j k x = p.coefficient j k y) → x = y := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply p.eq_zero_of_coefficient
    intro j k
    rw [map_sub, hxy j k, sub_self]
  let φ : K0 →ₗ[ℂ] K0 :=
    { toFun := φ'
      map_add' := fun x y => hext _ _ fun j k => by
        rw [hφ', map_add, map_add, hφ', hφ', mul_add]
      map_smul' := fun c x => hext _ _ fun j k => by
        rw [hφ', RingHom.id_apply, map_smul, map_smul, hφ', smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
  have hcoeff : ∀ j k f, p.coefficient j k (φ f) = μ j k * p.coefficient j k f :=
    fun j k f => hφ' f j k
  refine ⟨φ, hcoeff, ?_, fun f f' hf => hext _ _ fun j k => by rw [hf, hcoeff]⟩
  intro w f hf
  apply laurent_mem_grading_of_coefficient p
  intro j k hjk
  rw [hcoeff] at hjk
  by_contra hdeg
  apply hjk
  have hh := p.coefficient_eq_zero j k w ((p.degreeEquiv w).symm ⟨f, hf⟩) (Ne.symm hdeg)
  rw [LinearEquiv.apply_symm_apply] at hh
  change μ j k * p.coefficient j k f = 0
  rw [show p.coefficient j k f = 0 from hh, mul_zero]

end HodgeAtoms
