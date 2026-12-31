module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.injective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.laurent_action
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The inclusion of Borel loops into localized Borel loops. -/
private def loopInclusion : BorelLoopCohomologyRing Y ℂ →+* LocalizedBorelLoopCohomology Y ℂ :=
  (Algebra.TensorProduct.includeRight :
    BorelLoopCohomologyRing Y ℂ →ₐ[MvPolynomial Bool ℂ] LocalizedBorelLoopCohomology Y ℂ).toRingHom

private theorem loopInclusion_apply (p : BorelLoopCohomologyRing Y ℂ) :
    loopInclusion Y p = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p := rfl

private theorem loopInclusion_algebraMap (s : MvPolynomial Bool ℂ) :
    loopInclusion Y (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s) =
      algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ) s :=
  (Algebra.TensorProduct.includeRight :
    BorelLoopCohomologyRing Y ℂ →ₐ[MvPolynomial Bool ℂ]
      LocalizedBorelLoopCohomology Y ℂ).commutes s

/-- The inclusion of loops is the map to localized loops used for the rational series. -/
private theorem loopInclusion_eq (p : BorelLoopCohomologyRing Y ℂ) :
    loopInclusion Y p = borelLoopToRational Y p :=
  (loopInclusion_apply Y p).trans (borelLoopToRational_apply Y p).symm

/-- Clearing the denominator of a localized loop. -/
private theorem loopInclusion_denominator_mul
    (s : ↥(Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
    (p : BorelLoopCohomologyRing Y ℂ) :
    loopInclusion Y (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s.val) *
      ((Localization.mk 1 s : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) =
      loopInclusion Y p := by
  rw [loopInclusion_algebraMap, ← Algebra.smul_def, TensorProduct.smul_tmul',
    Localization.smul_mk, smul_eq_mul, mul_one, Localization.mk_self, loopInclusion_apply]

/-- If a localized loop over a space with trivial action expands at infinity, then its regular value
at `λ = 0` has, in each loop degree, the value at `λ = 0` of the corresponding coefficient of the
expansion. -/
@[blueprint "regular_fixed_divisor_kirwan_value_expansion_coefficient"]
theorem regularFixedDivisorKirwanValue_coeff_of_expansion (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+* BorelCohomologyRing F ℂ),
      e Polynomial.X = borelLambda F ℂ →
      (∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F (fun _ _ => rfl) a) →
      ∀ (point : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
        (v : LocalizedBorelLoopCohomology F ℂ)
        (w : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) (a : ℤ → BorelCohomologyRing F ℂ),
        point.val = 0 → RegularFixedDivisorKirwanValue F point v w →
          BorelLoopExpansionAtInfinity F ℂ v a → ∀ z, w.coeff z = (e.symm (a z)).coeff 0 := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro e heX heC point v w a hpoint hw ha z
  obtain ⟨s', p', -, hu, h1, h2⟩ := (regularFixedDivisorKirwanValue_def F point v w).mp hw
  obtain ⟨hbd, s, p, hinj, hv, hsa⟩ := (borelLoopExpansionAtInfinity_iff F ℂ v a).mp ha
  rw [hpoint, ← Polynomial.coeff_zero_eq_eval_zero] at hu h2
  rw [← Polynomial.coeff_zero_eq_eval_zero] at h2
  let θ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) →+*
      LocalizedBorelLoopCohomology F ℂ :=
    Polynomial.eval₂RingHom' (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
      fun q => by
        rw [localizedLambda_def]
        exact (Algebra.commutes (MvPolynomial.X true : MvPolynomial Bool ℂ)
          (fixedDivisorBorelLaurentEvaluation F q)).symm
  have hspec := fixedDivisorBorelLaurentEvaluation_spec F
  refine laurentQuotient_coeff_of_convolution e θ
    (fixedDivisorBorelLaurentEvaluation_eval₂_injective F) (loopInclusion F)
    (fun h => ?_) (fun n => ?_) ?_
    (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) s.val) p (fun x => ?_) v ?_ a hbd
    hinj hsa (s'.map (Subalgebra.center ℂ _).val.toRingHom) p' h1 w hu h2 z
  · refine (Polynomial.eval₂_C _ _).trans ((hspec.1 h).trans ?_)
    rw [heC, loopInclusion_eq]
    exact (embedOrdinaryToLocalized_spec.1 F h).trans
      (borelLoopToRational_C_ordinary F (fun _ _ => rfl) h).symm
  · refine (Polynomial.eval₂_C _ _).trans ((hspec.2.2 n).trans ?_)
    rw [map_pow, loopInclusion_eq, borelLoopToRational_X, localizedZ_def]
  · refine (Polynomial.eval₂_X _ _).trans ?_
    rw [heX, loopInclusion_eq, borelLoopToRational_C_lambda]
  · rw [loopInclusion_algebraMap]
    exact Algebra.commutes _ _
  · rw [hv]
    exact loopInclusion_denominator_mul F s p

end HodgeAtoms
