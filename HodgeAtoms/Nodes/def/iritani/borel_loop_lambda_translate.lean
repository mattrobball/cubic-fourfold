module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate_neg

public noncomputable section

namespace HodgeAtoms

/-- The equivariant parameter translation `e^{z∂λ} : H_T^*(F)[z] → H_T^*(F)[z]` for a space
`F` with trivial `ℂˣ`-action: it fixes ordinary cohomology classes and `z`, and sends the
equivariant parameter `borelLambda F ℂ` to `borelLambda F ℂ + z`. It is the polynomial-ring
translation transported along the sealed polynomial presentation
`borelTrivialActionPolynomialEquiv`. -/
@[blueprint "borel_loop_lambda_translate"]
def borelLoopLambdaTranslate (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    BorelLoopCohomologyRing F ℂ →+* BorelLoopCohomologyRing F ℂ :=
  let e := borelTrivialActionPolynomialEquiv F htriv
  Polynomial.eval₂RingHom'
    ((Polynomial.eval₂RingHom'
      (Polynomial.C.comp (ordinaryToBorelCohomology F htriv).toRingHom)
      (Polynomial.C (borelLambda F ℂ) + Polynomial.X)
      (fun a => by
        simp only [RingHom.comp_apply]
        apply Commute.add_right
        · show Polynomial.C (ordinaryToBorelCohomology F htriv a) *
              Polynomial.C (borelLambda F ℂ) =
            Polynomial.C (borelLambda F ℂ) *
              Polynomial.C (ordinaryToBorelCohomology F htriv a)
          rw [← Polynomial.C_mul, ← Polynomial.C_mul,
            borelLambda_comm F ℂ (ordinaryToBorelCohomology F htriv a)]
        · exact (Polynomial.commute_X _).symm)).comp e.symm.toRingHom)
    Polynomial.X
    (fun _ => (Polynomial.commute_X _).symm)

/-- The translation `e^{z∂λ}` fixes the loop variable `z`. -/
theorem borelLoopLambdaTranslate_X (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    borelLoopLambdaTranslate F htriv Polynomial.X = Polynomial.X := by
  classical
  simp [borelLoopLambdaTranslate]

/-- The translation `e^{z∂λ}` sends the constant equivariant parameter to `λ + z`. -/
theorem borelLoopLambdaTranslate_C_lambda (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    borelLoopLambdaTranslate F htriv (Polynomial.C (borelLambda F ℂ)) =
      Polynomial.C (borelLambda F ℂ) + Polynomial.X := by
  classical
  have heX : borelTrivialActionPolynomialEquiv F htriv Polynomial.X =
      borelLambda F ℂ :=
    (borelTrivialActionPolynomialEquiv_spec F htriv).2
  have hsymm : (borelTrivialActionPolynomialEquiv F htriv).symm (borelLambda F ℂ) =
      Polynomial.X := by
    rw [RingEquiv.symm_apply_eq]
    exact heX.symm
  simp [borelLoopLambdaTranslate, hsymm]

/-- The translation `e^{z∂λ}` fixes constant ordinary cohomology classes. -/
theorem borelLoopLambdaTranslate_C_ordinary (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (a : OrdinaryCohomologyRing F ℂ) :
    borelLoopLambdaTranslate F htriv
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
  simp [borelLoopLambdaTranslate, hsymm]

/-- The negative translation `e^{-z∂λ}` undoes the translation `e^{z∂λ}`:
`e^{-z∂λ} (e^{z∂λ} p) = p` for every loop class `p`. -/
theorem borelLoopLambdaTranslateNeg_comp_translate (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (p : BorelLoopCohomologyRing F ℂ) :
    borelLoopLambdaTranslateNeg F htriv (borelLoopLambdaTranslate F htriv p) = p := by
  classical
  have hC : ∀ b : BorelCohomologyRing F ℂ,
      borelLoopLambdaTranslateNeg F htriv
        (borelLoopLambdaTranslate F htriv (Polynomial.C b)) = Polynomial.C b := by
    intro b
    have hsub : ∀ q : Polynomial (OrdinaryCohomologyRing F ℂ),
        borelLoopLambdaTranslateNeg F htriv
          (borelLoopLambdaTranslate F htriv
            (Polynomial.C (borelTrivialActionPolynomialEquiv F htriv q))) =
          Polynomial.C (borelTrivialActionPolynomialEquiv F htriv q) := by
      intro q
      induction q using Polynomial.induction_on with
      | C a =>
        rw [(borelTrivialActionPolynomialEquiv_spec F htriv).1 a,
          borelLoopLambdaTranslate_C_ordinary, borelLoopLambdaTranslateNeg_C_ordinary]
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a _ih =>
        have hlam : borelLoopLambdaTranslateNeg F htriv
            (borelLoopLambdaTranslate F htriv (Polynomial.C (borelLambda F ℂ))) =
            Polynomial.C (borelLambda F ℂ) := by
          rw [borelLoopLambdaTranslate_C_lambda, map_add,
            borelLoopLambdaTranslateNeg_C_lambda, borelLoopLambdaTranslateNeg_X,
            sub_add_cancel]
        have heq : Polynomial.C
            (borelTrivialActionPolynomialEquiv F htriv
              (Polynomial.C a * Polynomial.X ^ (n + 1))) =
            Polynomial.C (ordinaryToBorelCohomology F htriv a) *
              (Polynomial.C (borelLambda F ℂ)) ^ (n + 1) := by
          simp [map_mul, map_pow, (borelTrivialActionPolynomialEquiv_spec F htriv).1 a,
            (borelTrivialActionPolynomialEquiv_spec F htriv).2]
        rw [heq]
        simp only [map_mul, map_pow, borelLoopLambdaTranslate_C_ordinary,
          borelLoopLambdaTranslateNeg_C_ordinary, hlam]
    have hb := hsub ((borelTrivialActionPolynomialEquiv F htriv).symm b)
    rwa [RingEquiv.apply_symm_apply] at hb
  have hX : borelLoopLambdaTranslateNeg F htriv
      (borelLoopLambdaTranslate F htriv (Polynomial.X : BorelLoopCohomologyRing F ℂ)) =
      Polynomial.X := by
    rw [borelLoopLambdaTranslate_X, borelLoopLambdaTranslateNeg_X]
  have hhom : (borelLoopLambdaTranslateNeg F htriv).comp
        (borelLoopLambdaTranslate F htriv) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, RingHom.id_apply]
      exact hC b
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      exact hX
  have hcongr := RingHom.congr_fun hhom p
  simpa using hcongr

/-- The translation `e^{z∂λ}` undoes the negative translation `e^{-z∂λ}`:
`e^{z∂λ} (e^{-z∂λ} p) = p` for every loop class `p`. -/
theorem borelLoopLambdaTranslate_comp_neg (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (p : BorelLoopCohomologyRing F ℂ) :
    borelLoopLambdaTranslate F htriv (borelLoopLambdaTranslateNeg F htriv p) = p := by
  classical
  have hC : ∀ b : BorelCohomologyRing F ℂ,
      borelLoopLambdaTranslate F htriv
        (borelLoopLambdaTranslateNeg F htriv (Polynomial.C b)) = Polynomial.C b := by
    intro b
    have hsub : ∀ q : Polynomial (OrdinaryCohomologyRing F ℂ),
        borelLoopLambdaTranslate F htriv
          (borelLoopLambdaTranslateNeg F htriv
            (Polynomial.C (borelTrivialActionPolynomialEquiv F htriv q))) =
          Polynomial.C (borelTrivialActionPolynomialEquiv F htriv q) := by
      intro q
      induction q using Polynomial.induction_on with
      | C a =>
        rw [(borelTrivialActionPolynomialEquiv_spec F htriv).1 a,
          borelLoopLambdaTranslateNeg_C_ordinary, borelLoopLambdaTranslate_C_ordinary]
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a _ih =>
        have hlam : borelLoopLambdaTranslate F htriv
            (borelLoopLambdaTranslateNeg F htriv (Polynomial.C (borelLambda F ℂ))) =
            Polynomial.C (borelLambda F ℂ) := by
          rw [borelLoopLambdaTranslateNeg_C_lambda, map_sub,
            borelLoopLambdaTranslate_C_lambda, borelLoopLambdaTranslate_X,
            add_sub_cancel_right]
        have heq : Polynomial.C
            (borelTrivialActionPolynomialEquiv F htriv
              (Polynomial.C a * Polynomial.X ^ (n + 1))) =
            Polynomial.C (ordinaryToBorelCohomology F htriv a) *
              (Polynomial.C (borelLambda F ℂ)) ^ (n + 1) := by
          simp [map_mul, map_pow, (borelTrivialActionPolynomialEquiv_spec F htriv).1 a,
            (borelTrivialActionPolynomialEquiv_spec F htriv).2]
        rw [heq]
        simp only [map_mul, map_pow, borelLoopLambdaTranslateNeg_C_ordinary,
          borelLoopLambdaTranslate_C_ordinary, hlam]
    have hb := hsub ((borelTrivialActionPolynomialEquiv F htriv).symm b)
    rwa [RingEquiv.apply_symm_apply] at hb
  have hX : borelLoopLambdaTranslate F htriv
      (borelLoopLambdaTranslateNeg F htriv (Polynomial.X : BorelLoopCohomologyRing F ℂ)) =
      Polynomial.X := by
    rw [borelLoopLambdaTranslateNeg_X, borelLoopLambdaTranslate_X]
  have hhom : (borelLoopLambdaTranslate F htriv).comp
        (borelLoopLambdaTranslateNeg F htriv) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, RingHom.id_apply]
      exact hC b
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      exact hX
  have hcongr := RingHom.congr_fun hhom p
  simpa using hcongr

end HodgeAtoms
