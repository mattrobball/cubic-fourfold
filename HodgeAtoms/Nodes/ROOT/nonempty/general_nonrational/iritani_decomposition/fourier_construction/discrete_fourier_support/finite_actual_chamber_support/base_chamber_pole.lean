module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.injective
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.translation
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.linear
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import TauCeti.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.LineRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "A[" F "]" => LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
local notation "B[" F "]" => LocalizedBorelLoopCohomology F ℂ

theorem exists_theta_of_borelLoopToRational (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ p : BorelLoopCohomologyRing F ℂ,
      ∃ P : Polynomial A[F],
        P.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
          borelLoopToRational F p := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro p
  let ev := fixedDivisorBorelLaurentEvaluation F
  have hcomm : ∀ a : A[F], Commute (ev a) (localizedLambda F) := by
    intro a
    rw [localizedLambda_def]
    exact (Algebra.commutes (MvPolynomial.X true : MvPolynomial Bool ℂ) (ev a)).symm
  let theta : Polynomial A[F] →+* B[F] := Polynomial.eval₂RingHom' ev (localizedLambda F) hcomm
  have hthetaC : ∀ a : A[F], theta (Polynomial.C a) = ev a := fun a => Polynomial.eval₂_C _ _
  have hthetaX : theta Polynomial.X = localizedLambda F := Polynomial.eval₂_X _ _
  have htheta_apply : ∀ P : Polynomial A[F],
      theta P = P.eval₂ ev (localizedLambda F) := fun _ => rfl
  let e := borelTrivialActionPolynomialEquiv F (fun _ _ => rfl)
  have heC : ∀ a : OrdinaryCohomologyRing F ℂ, e (Polynomial.C a) =
      ordinaryToBorelCohomology F (fun _ _ => rfl) a :=
    (borelTrivialActionPolynomialEquiv_spec F (fun _ _ => rfl)).1
  have heX : e Polynomial.X = borelLambda F ℂ :=
    (borelTrivialActionPolynomialEquiv_spec F (fun _ _ => rfl)).2
  let CL : OrdinaryCohomologyRing F ℂ →+* A[F] := LaurentPolynomial.C
  have hAdd : ∀ x y : BorelLoopCohomologyRing F ℂ,
      borelLoopToRational F (x + y) =
        borelLoopToRational F x + borelLoopToRational F y := by
    intro x y
    simp [borelLoopToRational_apply, TensorProduct.tmul_add]
  have hMul : ∀ x y : BorelLoopCohomologyRing F ℂ,
      borelLoopToRational F (x * y) =
        borelLoopToRational F x * borelLoopToRational F y :=
    borelLoopToRational_mul F
  have hconstC : ∀ a : OrdinaryCohomologyRing F ℂ,
      theta (Polynomial.C (CL a)) =
        borelLoopToRational F (Polynomial.C (e (Polynomial.C a))) := by
    intro a
    rw [hthetaC]
    rw [heC]
    change ev (LaurentPolynomial.C a) = _
    rw [(fixedDivisorBorelLaurentEvaluation_spec F).1]
    rw [borelLoopToRational_C_ordinary F (fun _ _ => rfl) a]
    exact (embedOrdinaryToLocalized_spec).1 F a
  have hconst : ∀ q : Polynomial (OrdinaryCohomologyRing F ℂ),
      theta (q.map CL) =
        borelLoopToRational F (Polynomial.C (e q)) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      simpa [Polynomial.map_C] using hconstC a
    | add q1 q2 ih1 ih2 =>
      rw [Polynomial.map_add, map_add, ih1, ih2]
      have hR : Polynomial.C (e (q1 + q2)) =
          Polynomial.C (e q1) + Polynomial.C (e q2) := by
        rw [map_add, map_add]
      rw [hR, hAdd]
    | monomial n a ih =>
      have hq : Polynomial.C a * Polynomial.X ^ (n + 1) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
        rw [pow_succ, mul_assoc]
      rw [hq, Polynomial.map_mul, Polynomial.map_X, map_mul, ih, hthetaX]
      have hsq : e ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X) =
          e (Polynomial.C a * Polynomial.X ^ n) * borelLambda F ℂ := by
        rw [map_mul, heX]
      rw [hsq, Polynomial.C_mul, hMul, borelLoopToRational_C_lambda]
  have hzev : ev (LaurentPolynomial.T (1 : ℤ)) = localizedZ F := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    rw [pow_one, Nat.cast_one] at h
    rw [localizedZ_def]
    exact h
  have hthetaZ : theta (Polynomial.C (LaurentPolynomial.T (1 : ℤ))) = localizedZ F := by
    rw [hthetaC, hzev]
  have hmono : ∀ (n : ℕ) (coeff : BorelCohomologyRing F ℂ),
      ∃ P : Polynomial A[F],
        theta P = borelLoopToRational F (Polynomial.C coeff * Polynomial.X ^ n) := by
    intro n
    induction n with
    | zero =>
      intro coeff
      let q : Polynomial (OrdinaryCohomologyRing F ℂ) := e.symm coeff
      refine ⟨q.map CL, ?_⟩
      have h := hconst q
      rw [show e q = coeff from e.apply_symm_apply coeff] at h
      rw [pow_zero, mul_one]
      exact h
    | succ n ih =>
      intro coeff
      obtain ⟨P0, hP0⟩ := ih coeff
      refine ⟨P0 * Polynomial.C (LaurentPolynomial.T (1 : ℤ)), ?_⟩
      rw [map_mul, hP0, hthetaZ]
      have hq : Polynomial.C coeff * Polynomial.X ^ (n + 1) =
          (Polynomial.C coeff * Polynomial.X ^ n) * Polynomial.X := by
        rw [pow_succ, mul_assoc]
      have hR : borelLoopToRational F (Polynomial.C coeff * Polynomial.X ^ (n + 1)) =
          borelLoopToRational F (Polynomial.C coeff * Polynomial.X ^ n) *
            borelLoopToRational F Polynomial.X := by
        rw [hq, hMul]
      rw [hR, borelLoopToRational_X]
  induction p using Polynomial.induction_on with
  | C coeff =>
    obtain ⟨P, hP⟩ := hmono 0 coeff
    refine ⟨P, ?_⟩
    rw [pow_zero, mul_one] at hP
    change theta P = _
    exact hP
  | add p1 p2 ih1 ih2 =>
    obtain ⟨P1, hP1⟩ := ih1
    obtain ⟨P2, hP2⟩ := ih2
    change theta P1 = borelLoopToRational F p1 at hP1
    change theta P2 = borelLoopToRational F p2 at hP2
    refine ⟨P1 + P2, ?_⟩
    change theta (P1 + P2) = borelLoopToRational F (p1 + p2)
    rw [map_add, hP1, hP2]
    exact (hAdd p1 p2).symm
  | monomial n coeff ih =>
    obtain ⟨P0, hP0⟩ := ih
    change theta P0 = borelLoopToRational F (Polynomial.C coeff * Polynomial.X ^ n) at hP0
    refine ⟨P0 * Polynomial.C (LaurentPolynomial.T (1 : ℤ)), ?_⟩
    change theta (P0 * Polynomial.C (LaurentPolynomial.T (1 : ℤ))) =
      borelLoopToRational F (Polynomial.C coeff * Polynomial.X ^ (n + 1))
    rw [map_mul, hP0, hthetaZ]
    have hq : Polynomial.C coeff * Polynomial.X ^ (n + 1) =
        (Polynomial.C coeff * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    have hR : borelLoopToRational F (Polynomial.C coeff * Polynomial.X ^ (n + 1)) =
        borelLoopToRational F (Polynomial.C coeff * Polynomial.X ^ n) *
          borelLoopToRational F Polynomial.X := by
      rw [hq, hMul]
    rw [hR, borelLoopToRational_X]

noncomputable def centerT1 (F : Type) [TopologicalSpace F] :
    Subalgebra.center ℂ A[F] :=
  ⟨LaurentPolynomial.T (1 : ℤ), Subalgebra.mem_center_iff.mpr fun b =>
    (LaurentPolynomial.commute_T (1 : ℤ) b).eq.symm⟩

noncomputable def centerZ (F : Type) [TopologicalSpace F] (b : ℤ) :
    Subalgebra.center ℂ A[F] :=
  ⟨(b : A[F]) * LaurentPolynomial.T (1 : ℤ), by
    refine Subalgebra.mem_center_iff.mpr fun x => ?_
    calc x * ((b : A[F]) * LaurentPolynomial.T 1)
        = (x * (b : A[F])) * LaurentPolynomial.T 1 := by rw [← mul_assoc]
      _ = ((b : A[F]) * x) * LaurentPolynomial.T 1 := by
            rw [(Int.cast_commute b x).eq.symm]
      _ = (b : A[F]) * (x * LaurentPolynomial.T 1) := by rw [mul_assoc]
      _ = (b : A[F]) * (LaurentPolynomial.T 1 * x) := by
            rw [(LaurentPolynomial.commute_T (1 : ℤ) x).eq.symm]
      _ = ((b : A[F]) * LaurentPolynomial.T 1) * x := by rw [← mul_assoc]⟩

noncomputable def shiftPoly (F : Type) [TopologicalSpace F] (b : ℤ) :
    Polynomial A[F] →+* Polynomial A[F] := by
  let z : A[F] := ((-b : ℤ) : A[F]) * LaurentPolynomial.T (1 : ℤ)
  have hcomm : ∀ a : A[F], Commute (Polynomial.C a)
      (Polynomial.X + Polynomial.C z) := by
    intro a
    have hxz0 : Polynomial.C a * Polynomial.X = Polynomial.X * Polynomial.C a :=
      (Polynomial.X_mul_C a).symm
    have hz0 : a * z = z * a := by
      have h1 : a * ((-b : ℤ) : A[F]) = ((-b : ℤ) : A[F]) * a :=
        (Int.cast_commute (-b) a).eq.symm
      have h2 : a * LaurentPolynomial.T (1 : ℤ) =
          LaurentPolynomial.T (1 : ℤ) * a :=
        (LaurentPolynomial.commute_T (1 : ℤ) a).eq.symm
      calc a * z = a * (((-b : ℤ) : A[F]) * LaurentPolynomial.T 1) := rfl
        _ = (a * ((-b : ℤ) : A[F])) * LaurentPolynomial.T 1 := by rw [mul_assoc]
        _ = (((-b : ℤ) : A[F]) * a) * LaurentPolynomial.T 1 := by rw [h1]
        _ = ((-b : ℤ) : A[F]) * (a * LaurentPolynomial.T 1) := by rw [mul_assoc]
        _ = ((-b : ℤ) : A[F]) * (LaurentPolynomial.T 1 * a) := by rw [h2]
        _ = (((-b : ℤ) : A[F]) * LaurentPolynomial.T 1) * a := by rw [← mul_assoc]
    have hCz : Polynomial.C a * Polynomial.C z =
        Polynomial.C z * Polynomial.C a := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, hz0]
    show Polynomial.C a * (Polynomial.X + Polynomial.C z) =
      (Polynomial.X + Polynomial.C z) * Polynomial.C a
    rw [mul_add, add_mul, hxz0, hCz]
  exact Polynomial.eval₂RingHom' (Polynomial.C : A[F] →+* Polynomial A[F])
    (Polynomial.X + Polynomial.C z) hcomm

noncomputable def scaleCenterHom (F : Type) [TopologicalSpace F] :
    MvPolynomial Bool ℂ →ₐ[ℂ] Polynomial (Subalgebra.center ℂ A[F]) :=
  MvPolynomial.aeval (R := ℂ) (S₁ := Polynomial (Subalgebra.center ℂ A[F]))
    (fun i : Bool =>
      if i then (Polynomial.X : Polynomial (Subalgebra.center ℂ A[F]))
      else (Polynomial.C (centerT1 F) : Polynomial (Subalgebra.center ℂ A[F])))

noncomputable def scalePoly (F : Type) [TopologicalSpace F] (s : MvPolynomial Bool ℂ) :
    Polynomial A[F] :=
  Polynomial.map (Subalgebra.center ℂ A[F]).val.toRingHom (scaleCenterHom F s)

theorem scaleCenterHom_C (F : Type) [TopologicalSpace F] (r : ℂ) :
    scaleCenterHom F (MvPolynomial.C r) =
      Polynomial.C (algebraMap ℂ (Subalgebra.center ℂ A[F]) r) := by
  unfold scaleCenterHom
  rw [MvPolynomial.aeval_C]
  rfl

theorem scaleCenterHom_X_true (F : Type) [TopologicalSpace F] :
    scaleCenterHom F (MvPolynomial.X true) =
      (Polynomial.X : Polynomial (Subalgebra.center ℂ A[F])) := by
  unfold scaleCenterHom
  rw [MvPolynomial.aeval_X]
  rfl

theorem scaleCenterHom_X_false (F : Type) [TopologicalSpace F] :
    scaleCenterHom F (MvPolynomial.X false) =
      Polynomial.C (centerT1 F) := by
  unfold scaleCenterHom
  rw [MvPolynomial.aeval_X]
  rfl

theorem theta_shiftPoly (F : Type) [TopologicalSpace F] (b : ℤ)
    (P : Polynomial A[F]) :
    letI : MulAction ℂˣ F :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    (shiftPoly F b P).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
      localizedBorelTranslate F (fun _ _ => rfl) b
        (P.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let ev := fixedDivisorBorelLaurentEvaluation F
  have hcomm : ∀ a : A[F], Commute (ev a) (localizedLambda F) := by
    intro a
    rw [localizedLambda_def]
    exact (Algebra.commutes (MvPolynomial.X true : MvPolynomial Bool ℂ) (ev a)).symm
  let theta : Polynomial A[F] →+* B[F] :=
    Polynomial.eval₂RingHom' ev (localizedLambda F) hcomm
  have hthetaC : ∀ a : A[F], theta (Polynomial.C a) = ev a :=
    fun a => Polynomial.eval₂_C _ _
  have hthetaX : theta Polynomial.X = localizedLambda F := Polynomial.eval₂_X _ _
  let τ : B[F] →+* B[F] :=
    (localizedBorelTranslate F (fun _ _ => rfl) b).toRingEquiv.toRingHom
  have hzev : ev (LaurentPolynomial.T (1 : ℤ)) = localizedZ F := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    rw [pow_one, Nat.cast_one] at h
    rw [localizedZ_def]
    exact h
  have hevZ : ev (((-b : ℤ) : A[F]) * LaurentPolynomial.T (1 : ℤ)) =
      ((-b : ℂ) • localizedZ F) := by
    have hscalar : ((-b : ℤ) : ℂ) = -(b : ℂ) := by push_cast; ring
    rw [map_mul, map_intCast, hzev]
    calc (((-b : ℤ) : B[F])) * localizedZ F
        = algebraMap ℂ B[F] (((-b : ℤ) : ℂ)) * localizedZ F := by rw [map_intCast]
      _ = ((-b : ℤ) : ℂ) • localizedZ F := (Algebra.smul_def _ _).symm
      _ = (-(b : ℂ)) • localizedZ F := by rw [hscalar]
  have hsc : ∀ a : A[F], shiftPoly F b (Polynomial.C a) = Polynomial.C a := by
    intro a
    unfold shiftPoly
    dsimp only
    exact Polynomial.eval₂_C _ _
  have hsx : shiftPoly F b Polynomial.X =
      Polynomial.X + Polynomial.C (((-b : ℤ) : A[F]) * LaurentPolynomial.T (1 : ℤ)) := by
    unfold shiftPoly
    dsimp only
    exact Polynomial.eval₂_X _ _
  have hfun : theta.comp (shiftPoly F b) = τ.comp theta := by
    refine Polynomial.ringHom_ext' (RingHom.ext fun a => ?_) ?_
    · change theta (shiftPoly F b (Polynomial.C a)) = τ (theta (Polynomial.C a))
      rw [hsc, hthetaC]
      exact (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F b).1 a |>.symm
    · change theta (shiftPoly F b Polynomial.X) = τ (theta Polynomial.X)
      rw [hsx, map_add, hthetaX, hthetaC]
      change localizedLambda F + ev (((-b : ℤ) : A[F]) * LaurentPolynomial.T (1 : ℤ)) =
        localizedBorelTranslate F (fun _ _ => rfl) b (localizedLambda F)
      rw [hevZ, (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F b).2]
      rw [sub_eq_add_neg]
      rw [show (-(b : ℂ)) • localizedZ F = -((b : ℂ) • localizedZ F) from
        neg_smul (b : ℂ) (localizedZ F)]
  have h := RingHom.congr_fun hfun P
  change theta (shiftPoly F b P) = τ (theta P) at h
  change theta (shiftPoly F b P) = localizedBorelTranslate F (fun _ _ => rfl) b (theta P)
  exact h

theorem theta_scalePoly (F : Type) [TopologicalSpace F] (s : MvPolynomial Bool ℂ) :
    letI : MulAction ℂˣ F :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    (scalePoly F s).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
      algebraMap (MvPolynomial Bool ℂ) B[F] s := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let ev := fixedDivisorBorelLaurentEvaluation F
  have hcomm : ∀ a : A[F], Commute (ev a) (localizedLambda F) := by
    intro a
    rw [localizedLambda_def]
    exact (Algebra.commutes (MvPolynomial.X true : MvPolynomial Bool ℂ) (ev a)).symm
  let theta : Polynomial A[F] →+* B[F] :=
    Polynomial.eval₂RingHom' ev (localizedLambda F) hcomm
  have hthetaC : ∀ a : A[F], theta (Polynomial.C a) = ev a :=
    fun a => Polynomial.eval₂_C _ _
  have hthetaX : theta Polynomial.X = localizedLambda F := Polynomial.eval₂_X _ _
  have hzev : ev (LaurentPolynomial.T (1 : ℤ)) = localizedZ F := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    rw [pow_one, Nat.cast_one] at h
    rw [localizedZ_def]
    exact h
  have hevAlg : ∀ c : ℂ, ev (algebraMap ℂ A[F] c) = algebraMap ℂ B[F] c := by
    intro c
    have h1 : algebraMap ℂ A[F] c =
        LaurentPolynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c) := rfl
    rw [h1, (fixedDivisorBorelLaurentEvaluation_spec F).1]
    exact (embedOrdinaryToLocalized F).commutes c
  let φ : MvPolynomial Bool ℂ →+* Polynomial A[F] :=
    (Polynomial.mapRingHom (Subalgebra.center ℂ A[F]).val.toRingHom).comp
      (scaleCenterHom F).toRingHom
  let ψ : MvPolynomial Bool ℂ →+* B[F] :=
    algebraMap (MvPolynomial Bool ℂ) B[F]
  have hfun : theta.comp φ = ψ := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      dsimp only [φ, ψ, RingHom.comp_apply]
      change theta (Polynomial.map (Subalgebra.center ℂ A[F]).val.toRingHom
        (scaleCenterHom F (MvPolynomial.C r))) =
          algebraMap (MvPolynomial Bool ℂ) B[F] (MvPolynomial.C r)
      rw [scaleCenterHom_C, Polynomial.map_C, hthetaC]
      have hcoee : (Subalgebra.center ℂ A[F]).val.toRingHom
            (algebraMap ℂ (Subalgebra.center ℂ A[F]) r) =
          algebraMap ℂ A[F] r := rfl
      have hCalg' : algebraMap (MvPolynomial Bool ℂ) B[F] (MvPolynomial.C r) =
          algebraMap ℂ B[F] r := by
        change algebraMap (MvPolynomial Bool ℂ) B[F]
          (algebraMap ℂ (MvPolynomial Bool ℂ) r) = _
        exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ) B[F] r
      rw [hcoee, hevAlg, hCalg']
    · intro i
      cases i
      · dsimp only [φ, ψ, RingHom.comp_apply]
        change theta (Polynomial.map (Subalgebra.center ℂ A[F]).val.toRingHom
          (scaleCenterHom F (MvPolynomial.X false))) =
            algebraMap (MvPolynomial Bool ℂ) B[F] (MvPolynomial.X false)
        rw [scaleCenterHom_X_false, Polynomial.map_C, hthetaC]
        have hcoee : (Subalgebra.center ℂ A[F]).val.toRingHom (centerT1 F) =
            LaurentPolynomial.T (1 : ℤ) := rfl
        rw [hcoee, hzev]
        exact localizedZ_def F
      · dsimp only [φ, ψ, RingHom.comp_apply]
        change theta (Polynomial.map (Subalgebra.center ℂ A[F]).val.toRingHom
          (scaleCenterHom F (MvPolynomial.X true))) =
            algebraMap (MvPolynomial Bool ℂ) B[F] (MvPolynomial.X true)
        rw [scaleCenterHom_X_true, Polynomial.map_X, hthetaX]
        exact localizedLambda_def F
  have h := RingHom.congr_fun hfun s
  dsimp only [φ, ψ, RingHom.comp_apply] at h
  change theta (Polynomial.map (Subalgebra.center ℂ A[F]).val.toRingHom
    (scaleCenterHom F s)) = algebraMap (MvPolynomial Bool ℂ) B[F] s at h
  change theta (scalePoly F s) = algebraMap (MvPolynomial Bool ℂ) B[F] s at h
  change theta (scalePoly F s) = algebraMap (MvPolynomial Bool ℂ) B[F] s
  exact h


noncomputable def shiftZ (F : Type) [TopologicalSpace F] (b : ℤ) : A[F] :=
  ((-b : ℤ) : A[F]) * LaurentPolynomial.T (1 : ℤ)

theorem commute_shiftZ (F : Type) [TopologicalSpace F] (b : ℤ) (a : A[F]) :
    a * shiftZ F b = shiftZ F b * a := by
  have h1 : a * ((-b : ℤ) : A[F]) = ((-b : ℤ) : A[F]) * a :=
    (Int.cast_commute (-b) a).eq.symm
  have h2 : a * LaurentPolynomial.T (1 : ℤ) =
      LaurentPolynomial.T (1 : ℤ) * a :=
    (LaurentPolynomial.commute_T (1 : ℤ) a).eq.symm
  calc a * shiftZ F b = a * (((-b : ℤ) : A[F]) * LaurentPolynomial.T 1) := rfl
    _ = (a * ((-b : ℤ) : A[F])) * LaurentPolynomial.T 1 := by rw [mul_assoc]
    _ = (((-b : ℤ) : A[F]) * a) * LaurentPolynomial.T 1 := by rw [h1]
    _ = ((-b : ℤ) : A[F]) * (a * LaurentPolynomial.T 1) := by rw [mul_assoc]
    _ = ((-b : ℤ) : A[F]) * (LaurentPolynomial.T 1 * a) := by rw [h2]
    _ = (((-b : ℤ) : A[F]) * LaurentPolynomial.T 1) * a := by rw [← mul_assoc]

theorem eval_zero_shiftPoly (F : Type) [TopologicalSpace F] (b : ℤ)
    (P : Polynomial A[F]) :
    (shiftPoly F b P).eval 0 = P.eval (shiftZ F b) := by
  let ev0 : Polynomial A[F] →+* A[F] :=
    Polynomial.eval₂RingHom' (RingHom.id A[F]) 0 (fun a => by
      show a * 0 = 0 * a
      rw [mul_zero, zero_mul])
  let evz : Polynomial A[F] →+* A[F] :=
    Polynomial.eval₂RingHom' (RingHom.id A[F]) (shiftZ F b) (fun a => by
      show a * shiftZ F b = shiftZ F b * a
      exact commute_shiftZ F b a)
  have hfun : ev0.comp (shiftPoly F b) = evz := by
    refine Polynomial.ringHom_ext' (RingHom.ext fun a => ?_) ?_
    · change ev0 (shiftPoly F b (Polynomial.C a)) = evz (Polynomial.C a)
      rw [show shiftPoly F b (Polynomial.C a) = Polynomial.C a by
        unfold shiftPoly; dsimp only; exact Polynomial.eval₂_C _ _]
      simp [ev0, evz, Polynomial.eval₂RingHom'_apply]
    · change ev0 (shiftPoly F b Polynomial.X) = evz Polynomial.X
      rw [show shiftPoly F b Polynomial.X =
          Polynomial.X + Polynomial.C (shiftZ F b) by
        unfold shiftPoly; dsimp only; exact Polynomial.eval₂_X _ _]
      simp [ev0, evz, Polynomial.eval₂RingHom'_apply]
  have h := RingHom.congr_fun hfun P
  change Polynomial.eval₂ (RingHom.id A[F]) 0 (shiftPoly F b P) =
    Polynomial.eval₂ (RingHom.id A[F]) (shiftZ F b) P at h
  change Polynomial.eval₂ (RingHom.id A[F]) 0 (shiftPoly F b P) =
    Polynomial.eval₂ (RingHom.id A[F]) (shiftZ F b) P
  exact h

theorem eval_zero_shiftPoly_scalePoly (F : Type) [TopologicalSpace F] (b : ℤ)
    (s : MvPolynomial Bool ℂ) :
    (shiftPoly F b (scalePoly F s)).eval 0 =
      ((scaleCenterHom F s).eval (centerZ F (-b))).val := by
  rw [eval_zero_shiftPoly]
  have hz : shiftZ F b = (centerZ F (-b)).val := rfl
  rw [hz]
  change (Polynomial.map (Subalgebra.center ℂ A[F]).val.toRingHom (scaleCenterHom F s)).eval
    ((Subalgebra.center ℂ A[F]).val.toRingHom (centerZ F (-b))) = _
  rw [Polynomial.eval_map_apply]
  rfl

theorem eval_scaleCenterHom (F : Type) [TopologicalSpace F] (b : ℤ)
    (s : MvPolynomial Bool ℂ) :
    (scaleCenterHom F s).eval (centerZ F (-b)) =
      (MvPolynomial.aeval (R := ℂ) (S₁ := Subalgebra.center ℂ A[F])
        (fun i : Bool => if i then centerZ F (-b) else centerT1 F)).toRingHom s := by
  let lhs : MvPolynomial Bool ℂ →+* Subalgebra.center ℂ A[F] :=
    (Polynomial.evalRingHom (centerZ F (-b))).comp (scaleCenterHom F).toRingHom
  let rhs : MvPolynomial Bool ℂ →+* Subalgebra.center ℂ A[F] :=
    (MvPolynomial.aeval (R := ℂ) (S₁ := Subalgebra.center ℂ A[F])
      (fun i : Bool => if i then centerZ F (-b) else centerT1 F)).toRingHom
  have hfun : lhs = rhs := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      dsimp only [lhs, rhs, RingHom.comp_apply]
      change Polynomial.eval (centerZ F (-b)) (scaleCenterHom F (MvPolynomial.C r)) =
        MvPolynomial.aeval (R := ℂ) (S₁ := Subalgebra.center ℂ A[F])
          (fun i : Bool => if i then centerZ F (-b) else centerT1 F) (MvPolynomial.C r)
      rw [scaleCenterHom_C]
      simp [MvPolynomial.aeval_def]
    · intro i
      cases i
      · dsimp only [lhs, rhs, RingHom.comp_apply]
        change Polynomial.eval (centerZ F (-b)) (scaleCenterHom F (MvPolynomial.X false)) =
          MvPolynomial.aeval (R := ℂ) (S₁ := Subalgebra.center ℂ A[F])
            (fun i : Bool => if i then centerZ F (-b) else centerT1 F) (MvPolynomial.X false)
        rw [scaleCenterHom_X_false]
        simp [MvPolynomial.aeval_def]
      · dsimp only [lhs, rhs, RingHom.comp_apply]
        change Polynomial.eval (centerZ F (-b)) (scaleCenterHom F (MvPolynomial.X true)) =
          MvPolynomial.aeval (R := ℂ) (S₁ := Subalgebra.center ℂ A[F])
            (fun i : Bool => if i then centerZ F (-b) else centerT1 F) (MvPolynomial.X true)
        rw [scaleCenterHom_X_true]
        simp [MvPolynomial.aeval_def]
  exact RingHom.congr_fun hfun s

theorem dvd_of_homogeneous_eval_eq_zero
    (s : MvPolynomial Bool ℂ) (d : ℕ) (hsd : s.IsHomogeneous d) (k : ℂ)
    (h0 : MvPolynomial.eval (fun i : Bool => if i then k else 1) s = 0) :
    (MvPolynomial.X true - MvPolynomial.C k * MvPolynomial.X false) ∣ s := by
  let sh : MvPolynomial Bool ℂ →ₐ[ℂ] MvPolynomial Bool ℂ :=
    MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true + MvPolynomial.C k * MvPolynomial.X false
      else MvPolynomial.X false)
  let shInv : MvPolynomial Bool ℂ →ₐ[ℂ] MvPolynomial Bool ℂ :=
    MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true - MvPolynomial.C k * MvPolynomial.X false
      else MvPolynomial.X false)
  have hsh_true : sh (MvPolynomial.X true) =
      MvPolynomial.X true + MvPolynomial.C k * MvPolynomial.X false := by
    change MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true + MvPolynomial.C k * MvPolynomial.X false
      else MvPolynomial.X false) (MvPolynomial.X true) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hsh_false : sh (MvPolynomial.X false) = MvPolynomial.X false := by
    change MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true + MvPolynomial.C k * MvPolynomial.X false
      else MvPolynomial.X false) (MvPolynomial.X false) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hshInv_true : shInv (MvPolynomial.X true) =
      MvPolynomial.X true - MvPolynomial.C k * MvPolynomial.X false := by
    change MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true - MvPolynomial.C k * MvPolynomial.X false
      else MvPolynomial.X false) (MvPolynomial.X true) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hshInv_false : shInv (MvPolynomial.X false) = MvPolynomial.X false := by
    change MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true - MvPolynomial.C k * MvPolynomial.X false
      else MvPolynomial.X false) (MvPolynomial.X false) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hleft : shInv.comp sh = AlgHom.id ℂ (MvPolynomial Bool ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · change shInv (sh (MvPolynomial.X false)) = MvPolynomial.X false
      rw [hsh_false, hshInv_false]
    · change shInv (sh (MvPolynomial.X true)) = MvPolynomial.X true
      rw [hsh_true]
      change shInv (MvPolynomial.X true + MvPolynomial.C k * MvPolynomial.X false) = _
      have hCk : shInv (MvPolynomial.C k) = MvPolynomial.C k := by
        change shInv (algebraMap ℂ (MvPolynomial Bool ℂ) k) = _
        rw [shInv.commutes k]
        rfl
      rw [map_add, map_mul, hshInv_true, hCk, hshInv_false]
      ring
  have hleft_apply : ∀ q : MvPolynomial Bool ℂ, shInv (sh q) = q := by
    intro q
    have h := congrArg (fun f : MvPolynomial Bool ℂ →ₐ[ℂ] MvPolynomial Bool ℂ => f q) hleft
    simpa using h
  have hg : ∀ i : Bool,
      (if i then MvPolynomial.X true + MvPolynomial.C k * MvPolynomial.X false
        else MvPolynomial.X false).IsHomogeneous (1 : ℕ) := by
    intro i
    cases i
    · simpa using MvPolynomial.isHomogeneous_X ℂ false
    · simpa using (MvPolynomial.isHomogeneous_X ℂ true).add
        (MvPolynomial.isHomogeneous_C_mul_X k false)
  have hsh_hom : (sh s).IsHomogeneous d := by
    have h := hsd.aeval (R := ℂ) (τ := Bool)
      (fun i : Bool =>
        if i then MvPolynomial.X true + MvPolynomial.C k * MvPolynomial.X false
        else MvPolynomial.X false) hg
    simpa using h
  have heval_sh : MvPolynomial.eval (fun i : Bool => if i then (0 : ℂ) else 1) (sh s) =
      MvPolynomial.eval (fun i : Bool => if i then k else 1) s := by
    let v0 : Bool → ℂ := fun i => if i then 0 else 1
    let vk : Bool → ℂ := fun i => if i then k else 1
    let F0 : MvPolynomial Bool ℂ →+* ℂ := MvPolynomial.eval₂Hom (RingHom.id ℂ) v0
    let Fk : MvPolynomial Bool ℂ →+* ℂ := MvPolynomial.eval₂Hom (RingHom.id ℂ) vk
    have hcomp : F0.comp sh.toRingHom = Fk := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r
        change F0 (sh (MvPolynomial.C r)) = Fk (MvPolynomial.C r)
        have hsC : sh (MvPolynomial.C r) = MvPolynomial.C r := by
          change MvPolynomial.aeval (fun i : Bool =>
            if i then MvPolynomial.X true + MvPolynomial.C k * MvPolynomial.X false
            else MvPolynomial.X false) (MvPolynomial.C r) = _
          rw [MvPolynomial.aeval_C]
          rfl
        rw [hsC]
        simp [F0, Fk, v0, vk]
      · intro i
        cases i
        · change F0 (sh (MvPolynomial.X false)) = Fk (MvPolynomial.X false)
          rw [hsh_false]
          simp [F0, Fk, v0, vk]
        · change F0 (sh (MvPolynomial.X true)) = Fk (MvPolynomial.X true)
          rw [hsh_true]
          simp [F0, Fk, v0, vk]
    have h := RingHom.congr_fun hcomp s
    change MvPolynomial.eval₂ (RingHom.id ℂ) v0 (sh s) =
      MvPolynomial.eval₂ (RingHom.id ℂ) vk s at h
    change MvPolynomial.eval₂ (RingHom.id ℂ)
        (fun i : Bool => if i then (0 : ℂ) else 1) (sh s) =
      MvPolynomial.eval₂ (RingHom.id ℂ)
        (fun i : Bool => if i then k else 1) s
    exact h
  have heval_sh0 : MvPolynomial.eval (fun i : Bool => if i then (0 : ℂ) else 1) (sh s) = 0 := by
    rw [heval_sh]
    exact h0
  have hcoeff : (sh s).coeff (Finsupp.single false d) = 0 := by
    rw [MvPolynomial.eval_eq'] at heval_sh0
    by_cases hmem : Finsupp.single false d ∈ (sh s).support
    · have hsum : (∑ m ∈ (sh s).support,
          (sh s).coeff m * ∏ i, (if i then (0 : ℂ) else 1) ^ m i) =
          (sh s).coeff (Finsupp.single false d) := by
        rw [Finset.sum_eq_single (Finsupp.single false d)]
        · have hprod1 : (∏ i : Bool, (if i = true then (0 : ℂ) else 1) ^
              (Finsupp.single false d) i) = 1 := by
            rw [Fintype.prod_bool]
            simp
          rw [hprod1, mul_one]
        · intro m hm hne
          have hdeg : Finsupp.degree m = d := by
            by_contra hne_d
            exact ((sh s).mem_support_iff.mp hm) (hsh_hom.coeff_eq_zero hne_d)
          have hmt : m true ≠ 0 := by
            intro hzero
            apply hne
            ext i
            cases i
            · have hsum_deg : m false = d := by
                rw [Finsupp.degree_eq_sum] at hdeg
                have hsum_bool : (∑ i : Bool, m i) = m true + m false :=
                  Fintype.sum_bool (fun i : Bool => m i)
                rw [hsum_bool] at hdeg
                simpa [hzero] using hdeg
              simp [hsum_deg]
            · simpa using hzero
          have hprod : (∏ i : Bool, (if i then (0 : ℂ) else 1) ^ m i) = 0 := by
            rw [Fintype.prod_bool]
            have hpos : 0 < m true := Nat.pos_of_ne_zero hmt
            simp [hpos.ne']
          rw [hprod, mul_zero]
        · intro hnot
          exact (hnot hmem).elim
      rw [hsum] at heval_sh0
      exact heval_sh0
    · have hsum : (∑ m ∈ (sh s).support,
          (sh s).coeff m * ∏ i, (if i then (0 : ℂ) else 1) ^ m i) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hdeg : Finsupp.degree m = d := by
          by_contra hne_d
          exact ((sh s).mem_support_iff.mp hm) (hsh_hom.coeff_eq_zero hne_d)
        have hmt : m true ≠ 0 := by
          intro hzero
          have hsum_deg : m false = d := by
            rw [Finsupp.degree_eq_sum] at hdeg
            have hsum_bool : (∑ i : Bool, m i) = m true + m false :=
              Fintype.sum_bool (fun i : Bool => m i)
            rw [hsum_bool] at hdeg
            simpa [hzero] using hdeg
          have hm_eq : m = Finsupp.single false d := by
            ext i
            cases i
            · simp [hsum_deg]
            · simpa using hzero
          exact hmem (hm_eq ▸ hm)
        have hprod : (∏ i : Bool, (if i then (0 : ℂ) else 1) ^ m i) = 0 := by
          rw [Fintype.prod_bool]
          have hpos : 0 < m true := Nat.pos_of_ne_zero hmt
          simp [hpos.ne']
        rw [hprod, mul_zero]
      rw [hsum] at heval_sh0
      exact (MvPolynomial.notMem_support_iff.mp hmem)
  have hdivX : MvPolynomial.X true ∣ sh s := by
    rw [MvPolynomial.X_dvd_iff]
    intro m hm hzero
    have hdeg : Finsupp.degree m = d := by
      by_contra hne_d
      exact ((sh s).mem_support_iff.mp hm) (hsh_hom.coeff_eq_zero hne_d)
    have hsum_deg : m false = d := by
      rw [Finsupp.degree_eq_sum] at hdeg
      have hsum_bool : (∑ i : Bool, m i) = m true + m false :=
        Fintype.sum_bool (fun i : Bool => m i)
      rw [hsum_bool] at hdeg
      simpa [hzero] using hdeg
    have hm_eq : m = Finsupp.single false d := by
      ext i
      cases i
      · simp [hsum_deg]
      · simpa using hzero
    have hcne : (sh s).coeff m ≠ 0 := (sh s).mem_support_iff.mp hm
    rw [hm_eq] at hcne
    exact hcne hcoeff
  obtain ⟨r, hr⟩ := hdivX
  refine ⟨shInv r, ?_⟩
  calc s = shInv (sh s) := (hleft_apply s).symm
    _ = shInv (MvPolynomial.X true * r) := by rw [hr]
    _ = shInv (MvPolynomial.X true) * shInv r := by rw [map_mul]
    _ = (MvPolynomial.X true - MvPolynomial.C k * MvPolynomial.X false) * shInv r := by
        rw [hshInv_true]


noncomputable def centerTm1 (F : Type) [TopologicalSpace F] :
    Subalgebra.center ℂ A[F] :=
  ⟨LaurentPolynomial.T (-1 : ℤ), Subalgebra.mem_center_iff.mpr fun b =>
    (LaurentPolynomial.commute_T (-1 : ℤ) b).eq.symm⟩

theorem isUnit_centerT1 (F : Type) [TopologicalSpace F] :
    IsUnit (centerT1 F) := by
  refine ⟨⟨centerT1 F, centerTm1 F, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    change (LaurentPolynomial.T (1 : ℤ) : A[F]) * LaurentPolynomial.T (-1 : ℤ) = 1
    rw [← LaurentPolynomial.T_add]
    norm_num
  · apply Subtype.ext
    change (LaurentPolynomial.T (-1 : ℤ) : A[F]) * LaurentPolynomial.T (1 : ℤ) = 1
    rw [← LaurentPolynomial.T_add]
    norm_num

theorem eval_aeval_scaleCenter
    (F : Type) [TopologicalSpace F] (K : ℤ)
    (s : MvPolynomial Bool ℂ) (d : ℕ) (hsd : s.IsHomogeneous d) :
    (MvPolynomial.aeval (R := ℂ) (S₁ := Subalgebra.center ℂ A[F])
        (fun i : Bool => if i then centerZ F K else centerT1 F) s) =
      (centerT1 F) ^ d *
        algebraMap ℂ (Subalgebra.center ℂ A[F])
          (MvPolynomial.eval (fun i : Bool => if i then (K : ℂ) else (1 : ℂ)) s) := by
  let C := Subalgebra.center ℂ A[F]
  let zc : C := centerT1 F
  let vc : Bool → ℂ := fun i => if i then (K : ℂ) else 1
  let g : Bool → C := fun i => if i then centerZ F K else centerT1 F
  have hg : g = fun i : Bool => zc * algebraMap ℂ C (vc i) := by
    funext i
    apply Subtype.ext
    cases i
    · change (LaurentPolynomial.T (1 : ℤ) : A[F]) =
        (LaurentPolynomial.T (1 : ℤ) : A[F]) * algebraMap ℂ A[F] (1 : ℂ)
      simp
    · change (K : A[F]) * LaurentPolynomial.T (1 : ℤ) =
        (LaurentPolynomial.T (1 : ℤ) : A[F]) * algebraMap ℂ A[F] (K : ℂ)
      have hcast : algebraMap ℂ A[F] (K : ℂ) = (K : A[F]) :=
        map_intCast (algebraMap ℂ A[F]) K
      rw [hcast]
      exact (Int.cast_commute K (LaurentPolynomial.T (1 : ℤ) : A[F])).eq
  have hg' : (MvPolynomial.aeval (R := ℂ) (S₁ := C) g s) =
      MvPolynomial.eval₂ (algebraMap ℂ C)
        (fun i : Bool => zc * algebraMap ℂ C (vc i)) s := by
    rw [MvPolynomial.aeval_def]
    rw [hg]
  have hmap : MvPolynomial.eval₂ (algebraMap ℂ C)
        (fun i : Bool => algebraMap ℂ C (vc i)) s =
      algebraMap ℂ C (MvPolynomial.eval vc s) := by
    have h := (MvPolynomial.eval₂_comp_left (algebraMap ℂ C)
      (RingHom.id ℂ) vc s).symm
    change MvPolynomial.eval₂ (algebraMap ℂ C)
        (fun i : Bool => algebraMap ℂ C (vc i)) s =
      algebraMap ℂ C (MvPolynomial.eval vc s) at h
    exact h
  change MvPolynomial.aeval (R := ℂ) (S₁ := C) g s =
    (centerT1 F) ^ d * algebraMap ℂ C
      (MvPolynomial.eval (fun i : Bool => if i then (K : ℂ) else (1 : ℂ)) s)
  rw [hg']
  rw [show (fun i : Bool => zc * algebraMap ℂ C (vc i)) =
      fun i : Bool => zc * algebraMap ℂ C (vc i) from rfl]
  rw [MvPolynomial.IsHomogeneous.eval₂_const_mul hsd
    (algebraMap ℂ C) (fun i : Bool => algebraMap ℂ C (vc i)) zc]
  rw [hmap]

theorem isUnit_eval_scaleCenterHom (F : Type) [TopologicalSpace F] (K : ℕ) (hK : 0 < K)
    (s : MvPolynomial Bool ℂ)
    (hs : s ∈ Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})
    (hndvd : ¬ (MvPolynomial.X true - (K : ℂ) • MvPolynomial.X false) ∣ s) :
    IsUnit ((scaleCenterHom F s).eval (centerZ F (K : ℤ))) := by
  have hprop : s ≠ 0 ∧ ∃ d, s.IsHomogeneous d := by
    refine Submonoid.closure_induction ?_ ?_ ?_ hs
    · intro x hx
      exact hx
    · exact ⟨one_ne_zero, 0, MvPolynomial.isHomogeneous_one Bool ℂ⟩
    · intro x y hx hy hxP hyP
      refine ⟨mul_ne_zero hxP.1 hyP.1, ?_⟩
      obtain ⟨m, hm⟩ := hxP.2
      obtain ⟨n, hn⟩ := hyP.2
      exact ⟨m + n, by simpa using hm.mul hn⟩
  obtain ⟨hsne, d, hsd⟩ := hprop
  let c0 : ℂ := MvPolynomial.eval (fun i : Bool => if i then (K : ℂ) else (1 : ℂ)) s
  have hc0 : c0 ≠ 0 := by
    intro hc0zero
    apply hndvd
    have hdiv := dvd_of_homogeneous_eval_eq_zero s d hsd (K : ℂ) hc0zero
    convert hdiv using 1
    rw [show MvPolynomial.C (K : ℂ) * MvPolynomial.X false =
        (K : ℂ) • MvPolynomial.X false by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]]
  have heval := eval_aeval_scaleCenter F (K : ℤ) s d hsd
  have h1 : (scaleCenterHom F s).eval (centerZ F (K : ℤ)) =
      MvPolynomial.aeval (R := ℂ) (S₁ := Subalgebra.center ℂ A[F])
        (fun i : Bool => if i then centerZ F (K : ℤ) else centerT1 F) s := by
    have hb := eval_scaleCenterHom F (-(K : ℤ)) s
    simpa using hb
  rw [h1, heval]
  have hc0unit : IsUnit (algebraMap ℂ (Subalgebra.center ℂ A[F]) c0) :=
    (isUnit_iff_ne_zero.mpr hc0).map (algebraMap ℂ (Subalgebra.center ℂ A[F]))
  exact (isUnit_centerT1 F).pow d |>.mul hc0unit


theorem exists_fraction_rep (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ w : B[F],
      ∃ (s : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})
        (p : BorelLoopCohomologyRing F ℂ),
        w = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let P := MvPolynomial Bool ℂ
  let S : Submonoid P :=
    Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
  let L := BorelLoopCohomologyRing F ℂ
  let K := HomogeneousParameterLocalization ℂ
  have halg_mk : ∀ r : P, (algebraMap P K r : K) = Localization.mk r 1 := by
    intro r
    rfl
  have hmk_inv : ∀ s : S,
      (Localization.mk 1 s : K) * algebraMap P K s.val = 1 := by
    intro s
    rw [halg_mk s.val, Localization.mk_mul]
    simpa using Localization.mk_self s
  have hmk_inv' : ∀ s : S,
      algebraMap P K s.val * (Localization.mk 1 s : K) = 1 := by
    intro s
    rw [halg_mk s.val, Localization.mk_mul]
    simpa using Localization.mk_self s
  have hpure : ∀ (x : K) (p : L),
      ∃ (s : S) (q : L),
        x ⊗ₜ[P] p = Localization.mk 1 s ⊗ₜ[P] q := by
    intro x p
    obtain ⟨⟨num, s⟩, hsx⟩ := IsLocalization.surj S x
    refine ⟨s, (algebraMap P L num) * p, ?_⟩
    have hnum : num • (Localization.mk 1 s : K) = x := by
      rw [Algebra.smul_def]
      calc algebraMap P K num * Localization.mk 1 s
          = (x * algebraMap P K s.val) * Localization.mk 1 s := by rw [hsx.symm]
        _ = x * (algebraMap P K s.val * Localization.mk 1 s) := by rw [mul_assoc]
        _ = x := by rw [hmk_inv' s, mul_one]
    have hsmul : (algebraMap P L num) * p = num • p := (Algebra.smul_def num p).symm
    rw [hsmul]
    rw [← TensorProduct.smul_tmul (R := P) num (Localization.mk 1 s : K) p]
    rw [hnum]
  have hmk_shift : ∀ s t : S,
      t.val • (Localization.mk 1 (s * t) : K) = Localization.mk 1 s := by
    intro s t
    rw [Algebra.smul_def]
    have hcancel : ∀ y : K, y * algebraMap P K s.val = 1 → y = Localization.mk 1 s := by
      intro y hy
      calc y = y * 1 := (mul_one y).symm
        _ = y * (algebraMap P K s.val * (Localization.mk 1 s : K)) := by rw [hmk_inv' s]
        _ = (y * algebraMap P K s.val) * (Localization.mk 1 s : K) := by rw [mul_assoc]
        _ = Localization.mk 1 s := by rw [hy, one_mul]
    apply hcancel
    calc (algebraMap P K t.val * (Localization.mk 1 (s * t) : K)) *
          algebraMap P K s.val
        = (Localization.mk 1 (s * t) : K) * algebraMap P K (s * t).val := by
          rw [Submonoid.coe_mul, map_mul]
          ac_rfl
      _ = 1 := hmk_inv (s * t)
  have hden : ∀ (s t : S) (p : L),
      (Localization.mk 1 s : K) ⊗ₜ[P] p =
        Localization.mk 1 (s * t) ⊗ₜ[P] ((algebraMap P L t.val) * p) := by
    intro s t p
    rw [show (algebraMap P L t.val) * p = t.val • p from (Algebra.smul_def t.val p).symm]
    rw [← TensorProduct.smul_tmul (R := P) t.val (Localization.mk 1 (s * t) : K) p]
    congr 1
    exact (hmk_shift s t).symm
  have hadd : ∀ x y : B[F],
      (∃ (s : S) (p : L), x = Localization.mk 1 s ⊗ₜ[P] p) →
      (∃ (s : S) (p : L), y = Localization.mk 1 s ⊗ₜ[P] p) →
      ∃ (s : S) (p : L), x + y = Localization.mk 1 s ⊗ₜ[P] p := by
    rintro x y ⟨s1, p1, rfl⟩ ⟨s2, p2, rfl⟩
    refine ⟨s1 * s2,
      (algebraMap P L s2.val) * p1 + (algebraMap P L s1.val) * p2, ?_⟩
    rw [hden s1 s2 p1]
    have hcomm : s2 * s1 = s1 * s2 := by
      ext
      simp only [Submonoid.coe_mul]
      rw [mul_comm]
    have hden2 := hden s2 s1 p2
    rw [hcomm] at hden2
    rw [hden2]
    rw [← TensorProduct.tmul_add]
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul x p => exact hpure x p
  | add x y hx hy => exact hadd x y hx hy

/-- A nonzero regular value of the shifted series after a factor vanishing at the
evaluation point forces a pole along the negative-shift homogeneous parameter. -/
theorem hasPoleAlongHomogeneousParameter_of_regular_value
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (w : B[F]) (k : ℤ) (point : Subalgebra.center ℂ A[F]),
      IsNilpotent point →
      ∀ (mult : Polynomial A[F]), mult.eval point.val = 0 →
      ∀ (value : A[F]),
        RegularFixedDivisorKirwanValue F point
          ((mult.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) *
            localizedBorelTranslate F (fun _ _ => rfl) (-k) w) value →
        value ≠ 0 →
        HasPoleAlongHomogeneousParameter F
          (MvPolynomial.X true + (-(k : ℂ)) • MvPolynomial.X false) w := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro w k point hpoint mult hmzero value hval hne
  let ev := fixedDivisorBorelLaurentEvaluation F
  let lam := localizedLambda F
  let ht : ∀ (t : ℂˣ) (x : F), t • x = x := fun _ _ => rfl
  have hform : MvPolynomial.X true + (-(k : ℂ)) • MvPolynomial.X false =
      MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false := by
    rw [sub_eq_add_neg, neg_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hform' : (MvPolynomial.X true + (-(k : ℂ)) • MvPolynomial.X false) =
      (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false) := hform
  refine (hasPoleAlongHomogeneousParameter_iff F
    (MvPolynomial.X true + (-(k : ℂ)) • MvPolynomial.X false) w).mpr ?_
  refine ⟨exists_fraction_rep F w, ?_⟩
  intro s pL hrep
  by_contra hndvd
  have hndvd_div : ¬ (MvPolynomial.X true - MvPolynomial.C (k : ℂ) *
      MvPolynomial.X false) ∣ s.val := by
    intro hdiv
    refine hndvd ?_
    rw [hform']
    exact hdiv
  have hprop : s.val ≠ 0 ∧ ∃ n : ℕ, s.val.IsHomogeneous n := by
    refine Submonoid.closure_induction ?_ ?_ ?_ s.property
    · intro x hx
      exact hx
    · exact ⟨one_ne_zero, 0, MvPolynomial.isHomogeneous_one Bool ℂ⟩
    · intro x y hx hy hxP hyP
      refine ⟨mul_ne_zero hxP.1 hyP.1, ?_⟩
      obtain ⟨m, hm⟩ := hxP.2
      obtain ⟨n, hn⟩ := hyP.2
      exact ⟨m + n, by simpa using hm.mul hn⟩
  obtain ⟨hsne, d, hsd⟩ := hprop
  -- unit evaluation at centerZ k
  have hbaseUnit : IsUnit ((scaleCenterHom F s.val).eval (centerZ F k)) := by
    let C := Subalgebra.center ℂ A[F]
    let c0 : ℂ := MvPolynomial.eval (fun i : Bool => if i then (k : ℂ) else 1) s.val
    have hc0 : c0 ≠ 0 := by
      intro hzero
      exact hndvd_div (dvd_of_homogeneous_eval_eq_zero s.val d hsd (k : ℂ) hzero)
    have heval := eval_aeval_scaleCenter F k s.val d hsd
    have h1 : (scaleCenterHom F s.val).eval (centerZ F k) =
        MvPolynomial.aeval (R := ℂ) (S₁ := C)
          (fun i : Bool => if i then centerZ F k else centerT1 F) s.val := by
      have hb := eval_scaleCenterHom F (-k) s.val
      simpa using hb
    rw [h1, heval]
    have hc0unit : IsUnit (algebraMap ℂ C c0) :=
      (isUnit_iff_ne_zero.mpr hc0).map (algebraMap ℂ C)
    exact (isUnit_centerT1 F).pow d |>.mul hc0unit
  -- center shift polynomial
  let C := Subalgebra.center ℂ A[F]
  let centerShift : Polynomial C →+* Polynomial C :=
    Polynomial.eval₂RingHom' (Polynomial.C : C →+* Polynomial C)
      (Polynomial.X + Polynomial.C (centerZ F k))
      (fun a => Commute.all _ _)
  let Sc : Polynomial C := centerShift (scaleCenterHom F s.val)
  have hSc_map : Sc.map C.val.toRingHom =
      shiftPoly F (-k) (scalePoly F s.val) := by
    let mapHom : Polynomial C →+* Polynomial A[F] :=
      Polynomial.mapRingHom C.val.toRingHom
    have hcomp : mapHom.comp centerShift =
        (shiftPoly F (-k)).comp mapHom := by
      refine Polynomial.ringHom_ext' (RingHom.ext fun a => ?_) ?_
      · change mapHom (centerShift (Polynomial.C a)) =
          shiftPoly F (-k) (mapHom (Polynomial.C a))
        simp [mapHom, centerShift, shiftPoly, Polynomial.mapRingHom_comp_C,
          Polynomial.eval₂RingHom'_apply]
      · change mapHom (centerShift Polynomial.X) =
          shiftPoly F (-k) (mapHom Polynomial.X)
        simp [mapHom, centerShift, shiftPoly, centerZ, Polynomial.eval₂RingHom'_apply]
    have h := RingHom.congr_fun hcomp (scaleCenterHom F s.val)
    simpa [mapHom, Sc, scalePoly] using h
  have hSc_eval : (Sc.map C.val.toRingHom).eval₂ ev lam =
      localizedBorelTranslate F ht (-k)
        (algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val) := by
    rw [hSc_map]
    have h1 := theta_shiftPoly F (-k) (scalePoly F s.val)
    have h2 := theta_scalePoly F s.val
    simpa [ev, lam, ht] using
      h1.trans (congrArg (localizedBorelTranslate F ht (-k)) h2)
  -- unit of algebraMap from a denominator in the localization submonoid
  have hmk_inv : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s.val *
      (Localization.mk 1 s : HomogeneousParameterLocalization ℂ) = 1 := by
    have hC : ∀ r : MvPolynomial Bool ℂ,
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) r :
          HomogeneousParameterLocalization ℂ) = Localization.mk r 1 := by
      intro r
      rfl
    rw [hC, Localization.mk_mul]
    simpa using Localization.mk_self s
  have halgUnit : IsUnit (algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val) := by
    let inv : B[F] :=
      (Localization.mk 1 s : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (1 : BorelLoopCohomologyRing F ℂ)
    have hAlg : algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val =
        algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s.val ⊗ₜ[MvPolynomial Bool ℂ]
          (1 : BorelLoopCohomologyRing F ℂ) := by
      rw [Algebra.TensorProduct.algebraMap_apply']
      have hL : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) s.val =
          s.val • (1 : BorelLoopCohomologyRing F ℂ) := by
        rw [Algebra.smul_def, mul_one]
      rw [hL, ← TensorProduct.smul_tmul]
      congr 1
      rw [Algebra.smul_def, mul_one]
    have hleft : algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val * inv = 1 := by
      rw [hAlg, Algebra.TensorProduct.tmul_mul_tmul, hmk_inv, one_mul]
      rw [Algebra.TensorProduct.one_def]
    have hright : inv * algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val = 1 := by
      rw [hAlg, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hmk' : (Localization.mk 1 s : HomogeneousParameterLocalization ℂ) *
          algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s.val = 1 := by
        rw [mul_comm]
        exact hmk_inv
      rw [hmk']
      rw [Algebra.TensorProduct.one_def]
    exact ⟨⟨algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val, inv, hleft, hright⟩, rfl⟩
  have hSc_eval_unit : IsUnit ((Sc.map C.val.toRingHom).eval₂ ev lam) := by
    rw [hSc_eval]
    exact halgUnit.map (localizedBorelTranslate F ht (-k)).toRingEquiv.toRingHom
  -- unit evaluation at the exceptional/nilpotent point
  have hcenterShift_eval_point : Sc.eval point =
      (scaleCenterHom F s.val).eval (point + centerZ F k) := by
    let evp : Polynomial C →+* C :=
      Polynomial.eval₂RingHom' (RingHom.id C) point (fun a => Commute.all a point)
    let evq : Polynomial C →+* C :=
      Polynomial.eval₂RingHom' (RingHom.id C) (point + centerZ F k)
        (fun a => Commute.all a (point + centerZ F k))
    have hfun : evp.comp centerShift = evq := by
      refine Polynomial.ringHom_ext' (RingHom.ext fun a => ?_) ?_
      · change evp (centerShift (Polynomial.C a)) = evq (Polynomial.C a)
        simp [centerShift, evp, evq, Polynomial.eval₂RingHom'_apply]
      · change evp (centerShift Polynomial.X) = evq Polynomial.X
        simp [centerShift, evp, evq, Polynomial.eval₂RingHom'_apply]
    have h := RingHom.congr_fun hfun (scaleCenterHom F s.val)
    simpa [Sc, evp, evq] using h
  have hSc_eval_point_unit : IsUnit ((Sc.map C.val.toRingHom).eval point.val) := by
    have hmap_eval : (Sc.map C.val.toRingHom).eval point.val =
        C.val (Sc.eval point) := by
      have h := Polynomial.eval_map_apply (p := Sc) (f := C.val.toRingHom) (x := point)
      simpa using h
    have hcenterUnit : IsUnit ((scaleCenterHom F s.val).eval (point + centerZ F k)) := by
      have hsub : (point + centerZ F k) - centerZ F k = point := by abel
      have hnil : IsNilpotent ((point + centerZ F k) - centerZ F k) := by
        rw [hsub]
        exact hpoint
      have h := Polynomial.isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub
        (R := C) (P := scaleCenterHom F s.val)
        (a := point + centerZ F k) (b := centerZ F k)
        (by simpa [Polynomial.coe_aeval_eq_eval] using hbaseUnit) hnil
      simpa [Polynomial.coe_aeval_eq_eval] using h
    rw [hmap_eval, hcenterShift_eval_point]
    exact hcenterUnit.map C.val.toRingHom
  -- translate the denominator relation and build a regular value of the translated class
  obtain ⟨Ppoly, hPpoly⟩ := exists_theta_of_borelLoopToRational F pL
  have hQ_eval : (shiftPoly F (-k) Ppoly).eval₂ ev lam =
      localizedBorelTranslate F ht (-k) (borelLoopToRational F pL) := by
    have h1 := theta_shiftPoly F (-k) Ppoly
    have h2 := congrArg (localizedBorelTranslate F ht (-k)) hPpoly
    simpa [ev, lam, ht] using h1.trans h2
  have hw_mul : algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val * w =
      borelLoopToRational F pL := by
    rw [hrep]
    rw [Algebra.TensorProduct.algebraMap_apply']
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [show algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) s.val * pL =
        s.val • pL from (Algebra.smul_def s.val pL).symm]
    rw [← TensorProduct.smul_tmul]
    have hsmul_mk : s.val • (Localization.mk 1 s : HomogeneousParameterLocalization ℂ) = 1 := by
      rw [Algebra.smul_def, hmk_inv]
    rw [hsmul_mk]
    rw [borelLoopToRational_apply]
  have htransl_mul : (Sc.map C.val.toRingHom).eval₂ ev lam *
      localizedBorelTranslate F ht (-k) w =
      (shiftPoly F (-k) Ppoly).eval₂ ev lam := by
    have h := congrArg (localizedBorelTranslate F ht (-k)).toRingEquiv.toRingHom hw_mul
    change (localizedBorelTranslate F ht (-k)).toRingEquiv.toRingHom
      (algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val * w) =
      (localizedBorelTranslate F ht (-k)).toRingEquiv.toRingHom
        (borelLoopToRational F pL) at h
    rw [map_mul] at h
    rw [show (localizedBorelTranslate F ht (-k)).toRingEquiv.toRingHom
        (algebraMap (MvPolynomial Bool ℂ) (B[F]) s.val) =
        (Sc.map C.val.toRingHom).eval₂ ev lam from hSc_eval.symm] at h
    rw [show (localizedBorelTranslate F ht (-k)).toRingEquiv.toRingHom
        (borelLoopToRational F pL) =
        (shiftPoly F (-k) Ppoly).eval₂ ev lam from hQ_eval.symm] at h
    exact h
  obtain ⟨u, hu⟩ := hSc_eval_point_unit
  let w0 : A[F] := ((u⁻¹ : (A[F])ˣ) : A[F]) * (shiftPoly F (-k) Ppoly).eval point.val
  have hregv : RegularFixedDivisorKirwanValue F point
      (localizedBorelTranslate F ht (-k) w) w0 := by
    rw [regularFixedDivisorKirwanValue_def]
    refine ⟨Sc, shiftPoly F (-k) Ppoly, hSc_eval_unit, ?_, htransl_mul, ?_⟩
    · rw [← hu]
      exact u.isUnit
    · rw [← hu]
      dsimp [w0]
      rw [← mul_assoc]
      have hmul : ((u : A[F]) * ((u⁻¹ : (A[F])ˣ) : A[F])) = 1 := by
        simpa using congrArg (fun x : (A[F])ˣ => (x : A[F])) (Units.mul_inv u)
      rw [hmul, one_mul]
  have hzero_reg : RegularFixedDivisorKirwanValue F point
      ((mult.eval₂ ev lam) * localizedBorelTranslate F ht (-k) w) 0 := by
    have hm := regularFixedDivisorKirwanValue_eval₂_mul F point mult hregv
    simpa [hmzero] using hm
  have heq : (0 : A[F]) = value :=
    regularFixedDivisorKirwanValue_unique F point hzero_reg hval
  exact hne heq.symm



end HodgeAtoms
