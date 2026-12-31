module

public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import all HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import TauCeti.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4

public noncomputable section
open scoped TensorProduct
namespace HodgeAtoms

/-- A homogeneous loop inserted with denominator one has its original degree. -/
theorem localizedBorelLoopDegree_one (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] (n : ℕ)
    (p : BorelLoopCohomologyRing Y R) (hp : p ∈ borelLoopGrading Y n) :
    ((1 : HomogeneousParameterLocalization R) ⊗ₜ[MvPolynomial Bool R] p :
      LocalizedBorelLoopCohomology Y R) ∈ localizedBorelLoopDegree Y R (n : ℤ) := by
  apply Submodule.subset_span
  refine ⟨p, n, 1, 0, hp, MvPolynomial.isHomogeneous_one Bool R, by simp, ?_⟩
  rw [Localization.mk_one]

/-- Generators of a homogeneous localized piece. -/
theorem localizedBorelLoopDegree_eq_span (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] (d : ℤ) :
    localizedBorelLoopDegree Y R d = Submodule.span R
      {a | ∃ (p : BorelLoopCohomologyRing Y R) (n : ℕ)
        (s : ↥(Submonoid.closure {f : MvPolynomial Bool R |
          f ≠ 0 ∧ ∃ m : ℕ, f.IsHomogeneous m})) (m : ℕ),
        p ∈ borelLoopGrading Y n ∧ s.val.IsHomogeneous m ∧
          (n : ℤ) - 2 * (m : ℤ) = d ∧
          a = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p} := by
  rfl

/-- The algebra map from a homogeneous parameter polynomial of degree `m` lands in loop
degree `2m`. -/
theorem localizedBorelLoopDegree_algebraMap_mem (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (p : MvPolynomial Bool ℂ) (m : ℕ) (hp : p.IsHomogeneous m) :
    algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ) p ∈
      localizedBorelLoopDegree Y ℂ (2 * (m : ℤ)) := by
  show algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology Y ℂ)
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) ∈
    localizedBorelLoopDegree Y ℂ (2 * (m : ℤ))
  by_cases hz : p = 0
  · rw [hz, map_zero, map_zero]
    exact (localizedBorelLoopDegree Y ℂ _).zero_mem
  let s : ↥(Submonoid.closure {f : MvPolynomial Bool ℂ | f ≠ 0 ∧ ∃ m : ℕ, f.IsHomogeneous m}) :=
    ⟨p, Submonoid.subset_closure ⟨hz, m, hp⟩⟩
  let t := IsLocalization.mk' (HomogeneousParameterLocalization ℂ) 1 s
  have ht : algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology Y ℂ) t ∈
      localizedBorelLoopDegree Y ℂ (-(2 * (m : ℤ))) := by
    rw [localizedBorelLoopDegree_eq_span]
    apply Submodule.subset_span
    refine ⟨1, 0, s, m, SetLike.one_mem_graded (borelLoopGrading Y), hp, by simp, ?_⟩
    rw [Localization.mk_eq_mk'_apply]
    rfl
  have h : t * algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p = 1 :=
    (IsLocalization.mk'_spec (S := HomogeneousParameterLocalization ℂ) 1 s).trans (map_one _)
  have h' : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p * t = 1 :=
    (mul_comm _ _).trans h
  let : GradedRing (localizedBorelLoopDegree Y ℂ) :=
    { localizedBorelLoopDegreeGradedMonoid Y ℂ,
      DirectSum.IsInternal.chooseDecomposition (localizedBorelLoopDegree Y ℂ)
        (localizedBorelLoopDegree_isInternal Y ℂ) with }
  apply TauCeti.GradedAlgebra.mem_of_mul_mul_eq_self (localizedBorelLoopDegree Y ℂ)
    (neg_add_cancel _) ht
  · rw [← map_mul, h, map_one]
    exact SetLike.one_mem_graded (localizedBorelLoopDegree Y ℂ)
  · rw [← map_mul, h', map_one]
    exact SetLike.one_mem_graded (localizedBorelLoopDegree Y ℂ)
  · rw [← map_mul, h', map_one, one_mul]

end HodgeAtoms
