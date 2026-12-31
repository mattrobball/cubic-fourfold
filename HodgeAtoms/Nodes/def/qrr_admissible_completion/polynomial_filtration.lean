module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_0
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.filtration
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.poly_mul_mem
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.poly_one_mem
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.IsConnected
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Topology.Algebra.Module.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR





variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)




variable [LinearOrder J] (degΓ : Γ →+ ℤ)

/-- The graded ring structure of `P` for the total-degree grading. -/
@[instance_reducible]
def polyGradedAlgebra : GradedAlgebra (polyGrading degΓ degx).piece :=
  { toDecomposition := (polyGrading degΓ degx).isInternal.chooseDecomposition
    one_mem := poly_one_mem degΓ degx
    mul_mem := fun {u v} _ _ hx hy => poly_mul_mem degΓ degx u v ⟨_, hx⟩ ⟨_, hy⟩ }

instance polyGradedMonoid : SetLike.GradedMonoid (polyGrading degΓ degx).piece where
  one_mem := poly_one_mem degΓ degx
  mul_mem _ _ _ _ hx hy := poly_mul_mem degΓ degx _ _ ⟨_, hx⟩ ⟨_, hy⟩



theorem polyMonomial_mem (a : ℕ) (d : Γ) :
    polyMonomial Γ degx a d ∈ (polyGrading degΓ degx).piece (-2 * (a : ℤ) + degΓ d) := by
  classical
  have h := polyBasis_mem degΓ degx ((a, d), (0, ∅))
  have e : polyBasis Γ degx ((a, d), (0, ∅)) = polyMonomial Γ degx a d := by
    rw [polyBasis_apply, extBasis_empty]
    have h2 : MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ 0 = 1 := by simp
    rw [h2]
    simp only [AddMonoidAlgebra.basis_apply]
    rfl
  rw [e] at h
  simpa [polyDegree] using h


theorem filtrationGenerators_homogeneous (N : ℕ) (p : Poly Γ degx)
    (hp : p ∈ filtrationGenerators ω degx pos N) :
    ∃ w, p ∈ (polyGrading degΓ degx).piece w := by
  rcases hp with rfl | ⟨d, -, rfl⟩ | ⟨ℓ, -, -, rfl⟩ | ⟨j, -, rfl⟩
  · exact ⟨_, polyMonomial_mem degx degΓ _ _⟩
  · exact ⟨_, polyMonomial_mem degx degΓ _ _⟩
  · clear * -
    induction ℓ with
    | nil => exact ⟨0, by simpa using poly_one_mem degΓ degx⟩
    | cons j ℓ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, by simpa using poly_mul_mem degΓ degx _ _ ⟨_, polyVar_mem degx degΓ j⟩ ⟨_, hw⟩⟩
  · exact ⟨_, polyVar_mem degx degΓ j⟩

theorem filtration_isHomogeneous (n : ℕ) :
    letI := polyGradedAlgebra degx degΓ
    Ideal.IsHomogeneous (polyGrading degΓ degx).piece (filtration ω degx pos n) := by
  let gr := polyGradedAlgebra degx degΓ
  set S := filtrationGenerators ω degx pos (n + 1) with hS
  have hmem : ∀ a b p, p ∈ S → a * p * b ∈ filtration ω degx pos n := fun a b p hp =>
    (TwoSidedIdeal.span S).mul_mem_right _ _ ((TwoSidedIdeal.span S).mul_mem_left _ _
      (TwoSidedIdeal.subset_span hp))
  have key : ∀ p ∈ S, ∀ a b : Poly Γ degx, ∀ w,
      (DirectSum.decompose (polyGrading degΓ degx).piece (a * p * b) w : Poly Γ degx) ∈
        filtration ω degx pos n := by
    intro p hp a b w
    obtain ⟨v, hv⟩ := filtrationGenerators_homogeneous ω degx pos degΓ _ p hp
    induction a using DirectSum.Decomposition.inductionOn (polyGrading degΓ degx).piece with
    | zero => simp
    | add a a' ha ha' =>
      rw [add_mul, add_mul, DirectSum.decompose_add]
      exact Ideal.add_mem _ ha ha'
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn (polyGrading degΓ degx).piece with
      | zero => simp
      | add b b' hb hb' =>
        rw [mul_add, DirectSum.decompose_add]
        exact Ideal.add_mem _ hb hb'
      | @homogeneous j b =>
        have h := poly_mul_mem degΓ degx _ _ ⟨_, poly_mul_mem degΓ degx _ _ a ⟨p, hv⟩⟩ b
        by_cases hw : i + v + j = w
        · subst hw
          rw [DirectSum.decompose_of_mem_same _ h]
          exact hmem _ _ p hp
        · rw [DirectSum.decompose_of_mem_ne _ h hw]
          exact Ideal.zero_mem _
  intro w x hx
  have hx' : x ∈ TwoSidedIdeal.span S := hx
  rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hx'
  induction hx' using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨_, ⟨a, -, p, hp, rfl⟩, b, -, rfl⟩ := h
    exact key p hp a b w
  | zero => simp
  | add x y hxm hym hx1 hy1 =>
    rw [DirectSum.decompose_add]
    refine Ideal.add_mem _ (hx1 ?_) (hy1 ?_)
    · exact TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.mpr hxm
    · exact TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.mpr hym
  | neg x hxm hx1 =>
    rw [DirectSum.decompose_neg]
    exact Submodule.neg_mem _ (hx1 (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.mpr hxm))

end HodgeAtoms.QRR
