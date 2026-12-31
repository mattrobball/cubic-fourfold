module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Loop algebra over a space with trivial action. Let `e` be the class
`∑ ch a * (-λ)^(r - a)` and `τ` the translation `λ ↦ λ + z`. In the localized loop ring
`(λ + z) * (e * τ γ) = (∑ ch a * (-λ)^(r - a)) * τ (λ * γ)`. -/
@[blueprint "exceptional_center_loop_algebra"]
theorem borelLoopToRational_euler_translate (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (r : ℕ)
    (ch : Fin (r + 1) → OrdinaryCohomologyRing F ℂ) (γ : BorelLoopCohomologyRing F ℂ) :
    (localizedLambda F + localizedZ F) *
        borelLoopToRational F (Polynomial.C (∑ a : Fin (r + 1),
          ordinaryToBorelCohomology F htriv (ch a) * (-borelLambda F ℂ) ^ (r - a.val)) *
            borelLoopLambdaTranslate F htriv γ) =
      (∑ a : Fin (r + 1), trivialActionLocalizedHom F htriv (1 ⊗ₜ[ℂ] ch a) *
          (-(localizedLambda F)) ^ (r - a.val)) *
        borelLoopToRational F (borelLoopLambdaTranslate F htriv
          (Polynomial.C (borelLambda F ℂ) * γ)) := by
  have hsum : borelLoopToRational F (Polynomial.C (∑ a : Fin (r + 1),
        ordinaryToBorelCohomology F htriv (ch a) * (-borelLambda F ℂ) ^ (r - a.val))) =
      ∑ a : Fin (r + 1), trivialActionLocalizedHom F htriv (1 ⊗ₜ[ℂ] ch a) *
          (-(localizedLambda F)) ^ (r - a.val) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.C_mul, Polynomial.C_pow, borelLoopToRational_mul, borelLoopToRational_pow,
      borelLoopToRational_C_ordinary, Polynomial.C_neg, map_neg, borelLoopToRational_C_lambda]
  have hparam : localizedLambda F + localizedZ F =
      borelLoopToRational F (Polynomial.C (borelLambda F ℂ) + Polynomial.X) := by
    rw [map_add, borelLoopToRational_C_lambda, borelLoopToRational_X]
  have hcomm : ∀ (e : BorelCohomologyRing F ℂ) (q : BorelLoopCohomologyRing F ℂ),
      (Polynomial.C (borelLambda F ℂ) + Polynomial.X) * (Polynomial.C e * q) =
        Polynomial.C e * ((Polynomial.C (borelLambda F ℂ) + Polynomial.X) * q) := by
    intro e q
    rw [← mul_assoc, ← mul_assoc]
    refine congrArg (fun y => y * q) ?_
    rw [add_mul, mul_add, Polynomial.X_mul_C, ← Polynomial.C_mul, ← Polynomial.C_mul,
      borelLambda_comm]
  rw [hparam, ← borelLoopToRational_mul, hcomm, borelLoopToRational_mul, hsum,
    map_mul (borelLoopLambdaTranslate F htriv), borelLoopLambdaTranslate_C_lambda]

end HodgeAtoms
