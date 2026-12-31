module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology

public noncomputable section

namespace HodgeAtoms

/-- The equivariant parameter translation `e^{-z∂λ} : H_T^*(F)[z] → H_T^*(F)[z]` for a space
`F` with trivial `ℂˣ`-action: it fixes ordinary cohomology classes and `z`, and sends the
equivariant parameter `borelLambda F ℂ` to `borelLambda F ℂ - z`. It is the polynomial-ring
translation transported along the sealed polynomial presentation
`borelTrivialActionPolynomialEquiv`, the negative counterpart of
`borelLoopLambdaTranslate`. -/
@[blueprint "borel_loop_lambda_translate_neg"]
def borelLoopLambdaTranslateNeg (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    BorelLoopCohomologyRing F ℂ →+* BorelLoopCohomologyRing F ℂ :=
  let e := borelTrivialActionPolynomialEquiv F htriv
  Polynomial.eval₂RingHom'
    ((Polynomial.eval₂RingHom'
      (Polynomial.C.comp (ordinaryToBorelCohomology F htriv).toRingHom)
      (Polynomial.C (borelLambda F ℂ) - Polynomial.X)
      (fun a => by
        simp only [RingHom.comp_apply]
        apply Commute.sub_right
        · show Polynomial.C (ordinaryToBorelCohomology F htriv a) *
              Polynomial.C (borelLambda F ℂ) =
            Polynomial.C (borelLambda F ℂ) *
              Polynomial.C (ordinaryToBorelCohomology F htriv a)
          rw [← Polynomial.C_mul, ← Polynomial.C_mul,
            borelLambda_comm F ℂ (ordinaryToBorelCohomology F htriv a)]
        · exact (Polynomial.commute_X _).symm)).comp e.symm.toRingHom)
    Polynomial.X
    (fun _ => (Polynomial.commute_X _).symm)

/-- The negative translation `e^{-z∂λ}` fixes the loop variable `z`. -/
theorem borelLoopLambdaTranslateNeg_X (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    borelLoopLambdaTranslateNeg F htriv Polynomial.X = Polynomial.X := by
  classical
  simp [borelLoopLambdaTranslateNeg]

/-- The negative translation `e^{-z∂λ}` sends the constant equivariant parameter
to `λ - z`. -/
theorem borelLoopLambdaTranslateNeg_C_lambda (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    borelLoopLambdaTranslateNeg F htriv (Polynomial.C (borelLambda F ℂ)) =
      Polynomial.C (borelLambda F ℂ) - Polynomial.X := by
  classical
  have heX : borelTrivialActionPolynomialEquiv F htriv Polynomial.X =
      borelLambda F ℂ :=
    (borelTrivialActionPolynomialEquiv_spec F htriv).2
  have hsymm : (borelTrivialActionPolynomialEquiv F htriv).symm (borelLambda F ℂ) =
      Polynomial.X := by
    rw [RingEquiv.symm_apply_eq]
    exact heX.symm
  simp [borelLoopLambdaTranslateNeg, hsymm]

/-- The negative translation `e^{-z∂λ}` fixes constant ordinary cohomology classes. -/
theorem borelLoopLambdaTranslateNeg_C_ordinary (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (a : OrdinaryCohomologyRing F ℂ) :
    borelLoopLambdaTranslateNeg F htriv
        (Polynomial.C (ordinaryToBorelCohomology F htriv a)) =
      Polynomial.C (ordinaryToBorelCohomology F htriv a) := by
  classical
  have heC : borelTrivialActionPolynomialEquiv F htriv (Polynomial.C a) =
      ordinaryToBorelCohomology F htriv a :=
    (borelTrivialActionPolynomialEquiv_spec F htriv).1 a
  have hsymm : (borelTrivialActionPolynomialEquiv F htriv).symm
      (ordinaryToBorelCohomology F htriv a) =
    Polynomial.C a := by
    rw [RingEquiv.symm_apply_eq]
    exact heC.symm
  simp [borelLoopLambdaTranslateNeg, hsymm]

end HodgeAtoms
