module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q_lambda
public import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors.api
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

/-- Multiplication by a polynomial in the localized equivariant parameter scales the
expansion at infinity of a localized Borel loop termwise by the same polynomial
evaluated at the cohomology class of the parameter. -/
theorem borelLoopExpansionAtInfinity_aeval_localizedLambda (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (P : Polynomial ℂ)
    {f : LocalizedBorelLoopCohomology F ℂ} {a : ℤ → BorelCohomologyRing F ℂ}
    (hf : BorelLoopExpansionAtInfinity F ℂ f a) :
    BorelLoopExpansionAtInfinity F ℂ
      (Polynomial.aeval (localizedLambda F) P * f)
      (fun i => Polynomial.aeval (borelLambda F ℂ) P * a i) := by
  have hloc : localizedLambda F =
      algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) (MvPolynomial.X true) :=
    localizedLambda_def F
  have hLam : ∀ (n : ℕ), BorelLoopExpansionAtInfinity F ℂ
      (localizedLambda F ^ n * f) (fun i => borelLambda F ℂ ^ n * a i) := by
    intro n
    induction n with
    | zero => simpa using hf
    | succ k ih =>
      rw [pow_succ', hloc, mul_assoc]
      have hmul := borelLoopExpansionAtInfinity_lambda_mul F ℂ
        (v := localizedLambda F ^ k * f) (a := fun i => borelLambda F ℂ ^ k * a i) ih
      rw [hloc] at hmul
      rw [show (fun i => borelLambda F ℂ ^ (k + 1) * a i) =
          (fun i => borelLambda F ℂ * (borelLambda F ℂ ^ k * a i)) from by
        funext i
        rw [← mul_assoc, ← pow_succ']]
      exact hmul
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul]
    have hfun : (fun i => Polynomial.aeval (borelLambda F ℂ) (p + q) * a i) =
        (fun i => Polynomial.aeval (borelLambda F ℂ) p * a i +
          Polynomial.aeval (borelLambda F ℂ) q * a i) := by
      funext i
      rw [map_add, add_mul]
    rw [hfun]
    exact borelLoopExpansionAtInfinity_add F ℂ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    have hsc : (algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) c *
          localizedLambda F ^ n) * f =
        localizedLambda F ^ n * (c • f) := by
      rw [Algebra.smul_def c f, Algebra.commutes c (localizedLambda F ^ n), mul_assoc]
    have hcf : localizedLambda F ^ n * (c • f) = c • (localizedLambda F ^ n * f) := by
      calc localizedLambda F ^ n * (c • f)
          = localizedLambda F ^ n * (algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) c * f) := by
            rw [Algebra.smul_def c f]
        _ = (localizedLambda F ^ n * algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) c) * f := by
            rw [← mul_assoc]
        _ = (algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) c * localizedLambda F ^ n) * f := by
            rw [← Algebra.commutes c (localizedLambda F ^ n)]
        _ = algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) c * (localizedLambda F ^ n * f) := by
            rw [mul_assoc]
        _ = c • (localizedLambda F ^ n * f) := by
            rw [Algebra.smul_def c (localizedLambda F ^ n * f)]
    rw [hsc, hcf]
    have hseq : (fun i => Polynomial.aeval (borelLambda F ℂ) (Polynomial.monomial n c) * a i) =
        (fun i => c • (borelLambda F ℂ ^ n * a i)) := by
      funext i
      rw [Polynomial.aeval_monomial, Algebra.smul_def c (borelLambda F ℂ ^ n * a i), mul_assoc]
    rw [hseq]
    exact borelLoopExpansionAtInfinity_smul F ℂ c (hLam n)

end HodgeAtoms
