module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

attribute [local instance] MvPolynomial.gradedAlgebra

public section

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.chart_multiplication_injective"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.chart_multiplication_injective»
    (K : Type) [Field K]
    (F : ↥(MvPolynomial.homogeneousSubmodule (Fin 6) K 3))
    (hF : F ≠ 0) (i : Fin 6) :
    Function.Injective
      (fun g : HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) K) (MvPolynomial.X (R := K) i) =>
        HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin 6) K)
          (MvPolynomial.isHomogeneous_X _ _) 3 F.1 F.2 * g) := by
  intro g₁ g₂ h
  apply HomogeneousLocalization.val_injective
  have h' := congrArg HomogeneousLocalization.val h
  simp only [HomogeneousLocalization.val_mul] at h'
  have : IsDomain (Localization.Away (MvPolynomial.X (R := K) i : MvPolynomial (Fin 6) K)) :=
    IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        (by simp))
  refine mul_left_cancel₀ ?_ h'
  erw [HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', Ne, IsLocalization.mk'_eq_zero_iff]
  rintro ⟨m, hm⟩
  have hm0 : (m : MvPolynomial (Fin 6) K) ≠ 0 := by
    obtain ⟨n, hn⟩ := m.2
    rw [← hn]
    exact pow_ne_zero _ (MvPolynomial.X_ne_zero i)
  exact hF (Subtype.ext ((mul_eq_zero.mp hm).resolve_left hm0))
