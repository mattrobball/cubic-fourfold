module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.degree_shift

public section

namespace HodgeAtoms

set_option quotPrecheck false

/-- Coefficientwise extension of a composite of linear maps that is zero on
Borel classes is zero on loop classes. -/
theorem borelLoopMap_push_eq_zero
    {A B C : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [TopologicalSpace C] [MulAction ℂˣ C] [ContinuousSMul ℂˣ C]
    (L : BorelCohomologyRing B ℂ →ₗ[ℂ] BorelCohomologyRing C ℂ)
    (M : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ)
    (hLM : ∀ a, L (M a) = 0) (p : BorelLoopCohomologyRing A ℂ) :
    borelLoopMap L (borelLoopMap M p) = 0 := by
  apply Polynomial.ext
  intro n
  simp only [borelLoopMap_comp, borelLoopMap_coeff, Polynomial.coeff_zero]
  exact hLM _

/-- Coefficientwise extension of a composite of linear maps that is
multiplication by a fixed Borel class on Borel classes is multiplication by
its constant loop class on loop classes. -/
theorem borelLoopMap_push_eq_mul
    {A B : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (L : BorelCohomologyRing B ℂ →ₗ[ℂ] BorelCohomologyRing A ℂ)
    (M : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ)
    (c : BorelCohomologyRing A ℂ) (hLM : ∀ a, L (M a) = c * a)
    (p : BorelLoopCohomologyRing A ℂ) :
    borelLoopMap L (borelLoopMap M p) = Polynomial.C c * p := by
  apply Polynomial.ext
  intro n
  simp only [borelLoopMap_comp, borelLoopMap_coeff, Polynomial.coeff_C_mul]
  exact hLM _

end HodgeAtoms
