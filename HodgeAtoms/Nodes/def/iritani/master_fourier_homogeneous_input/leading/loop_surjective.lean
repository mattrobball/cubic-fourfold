module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map

public section

namespace HodgeAtoms

/-- A finitely supported family of classes is the coefficient family of a loop class. -/
@[blueprint "master_fourier_homogeneous_input_loop_of_coeff"]
theorem exists_borelLoop_of_coeff {F : Type} [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (q : ℕ →₀ BorelCohomologyRing F ℂ) :
    ∃ p : BorelLoopCohomologyRing F ℂ, ∀ n, p.coeff n = q n :=
  ⟨(Polynomial.toFinsuppIso _).symm (AddMonoidAlgebra.coeffEquiv.symm q), fun _ => rfl⟩

/-- Coefficientwise extension of a linear map is surjective on loop classes
whenever it is surjective on finitely supported coefficient families. -/
@[blueprint "master_fourier_homogeneous_input_loop_map_surjective_of_mapRange"]
theorem borelLoopMap_surjective_of_mapRange {F G : Type} [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] [TopologicalSpace G] [MulAction ℂˣ G]
    [ContinuousSMul ℂˣ G] (L : BorelCohomologyRing F ℂ →ₗ[ℂ] BorelCohomologyRing G ℂ)
    (hL : ∀ q : ℕ →₀ BorelCohomologyRing G ℂ, ∃ p : ℕ →₀ BorelCohomologyRing F ℂ,
      ∀ n, L (p n) = q n) :
    Function.Surjective (borelLoopMap L) := by
  intro u
  obtain ⟨p, hp⟩ := hL u.coeff
  obtain ⟨v, hv⟩ := exists_borelLoop_of_coeff p
  refine ⟨v, Polynomial.ext fun n => ?_⟩
  rw [borelLoopMap_coeff, hv, hp]

end HodgeAtoms
