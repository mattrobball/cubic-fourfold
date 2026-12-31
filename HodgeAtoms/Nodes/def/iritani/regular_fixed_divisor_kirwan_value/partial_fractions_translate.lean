module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.linear
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.finset
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.translation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.iritani_fixed_divisor_pullback
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.is_unit_localized_lambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.laurent_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_closure
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Eval.Defs

public noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

/-- `λ - c z` is a unit in localized Borel loop cohomology for every integer `c`. -/
theorem isUnit_localizedLambda_sub_smul_localizedZ_int (F : Type) [TopologicalSpace F]
    (c : ℤ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    IsUnit (localizedLambda F - (c : ℂ) • localizedZ F) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  by_cases hc : c = 0
  · subst hc
    simpa using isUnit_localizedLambda F
  · have h := isUnit_neg_localizedLambda_add_smul_localizedZ F c 0
    have heq : (-1 : ℂ) • localizedLambda F + ((c + 0 : ℤ) : ℂ) • localizedZ F =
        -(localizedLambda F - (c : ℂ) • localizedZ F) := by
      rw [show ((c + 0 : ℤ) : ℂ) = (c : ℂ) by norm_num]
      have hneg : (-1 : ℂ) • localizedLambda F = -localizedLambda F := by
        module
      rw [hneg]
      abel
    rw [heq] at h
    exact (IsUnit.neg_iff _).mp h

/-- The localized equivariant parameter is central in localized Borel loop cohomology. -/
theorem localizedLambda_comm_localizedBorel (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (y : LocalizedBorelLoopCohomology F ℂ) :
    localizedLambda F * y = y * localizedLambda F := by
  rw [localizedLambda_def]
  exact Algebra.commutes _ _

/-- The localized loop variable is central in localized Borel loop cohomology. -/
theorem localizedZ_comm_localizedBorel (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (y : LocalizedBorelLoopCohomology F ℂ) :
    localizedZ F * y = y * localizedZ F := by
  rw [localizedZ_def]
  exact Algebra.commutes _ _

/-- The denominator `λ - c z` commutes with every element for every integer `c`. -/
theorem localizedLambda_sub_smul_localizedZ_comm (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (c : ℤ)
    (y : LocalizedBorelLoopCohomology F ℂ) :
    (localizedLambda F - (c : ℂ) • localizedZ F) * y =
      y * (localizedLambda F - (c : ℂ) • localizedZ F) := by
  have hlam := localizedLambda_comm_localizedBorel F y
  have hz := localizedZ_comm_localizedBorel F y
  have hc : ((c : ℂ) • localizedZ F) * y = y * ((c : ℂ) • localizedZ F) := by
    rw [Algebra.smul_def (c : ℂ) (localizedZ F)]
    calc (algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) (c : ℂ) * localizedZ F) * y
        = algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) (c : ℂ) *
            (localizedZ F * y) := by rw [mul_assoc]
      _ = algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) (c : ℂ) *
            (y * localizedZ F) := by rw [hz]
      _ = (algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) (c : ℂ) * y) *
            localizedZ F := by rw [mul_assoc]
      _ = (y * algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) (c : ℂ)) *
            localizedZ F := by rw [Algebra.commutes (c : ℂ) y]
      _ = y * (algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) (c : ℂ) *
            localizedZ F) := by rw [mul_assoc]
  calc (localizedLambda F - (c : ℂ) • localizedZ F) * y
      = localizedLambda F * y - ((c : ℂ) • localizedZ F) * y := by rw [sub_mul]
    _ = y * localizedLambda F - y * ((c : ℂ) • localizedZ F) := by rw [hlam, hc]
    _ = y * (localizedLambda F - (c : ℂ) • localizedZ F) := by rw [mul_sub]

/-- A polynomial in `λ` with Laurent-polynomial coefficients has its value at `λ = 0` as its
regular fixed-divisor Kirwan value at the point `0`. -/
theorem regularFixedDivisorKirwanValue_eval₂_polynomial_lambda (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      RegularFixedDivisorKirwanValue F 0
        (q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) (q.eval 0) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro q
  refine (regularFixedDivisorKirwanValue_def F 0 _ _).mpr ⟨1, q, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.map_one, Polynomial.eval₂_one]
    exact isUnit_one
  · rw [Polynomial.map_one, Polynomial.eval_one]
    exact isUnit_one
  · rw [Polynomial.map_one, Polynomial.eval₂_one, one_mul]
  · rw [Polynomial.map_one, Polynomial.eval_one, one_mul]
    simp

/-- A Laurent polynomial in `z` evaluated at the fixed-divisor embedding has itself as regular
Kirwan value at `λ = 0`. -/
theorem regularFixedDivisorKirwanValue_fixedDivisorBorelLaurentEvaluation
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      RegularFixedDivisorKirwanValue F 0
        (fixedDivisorBorelLaurentEvaluation F b) b := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro b
  have h := regularFixedDivisorKirwanValue_eval₂_polynomial_lambda F (Polynomial.C b)
  simpa using h

/-- A single shifted pole with a nonzero shift has a regular Kirwan value at `0`. -/
theorem regularFixedDivisorKirwanValue_pole_ev (F : Type) [TopologicalSpace F]
    (c : ℤ) (hc : c ≠ 0)
    (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∃ w : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      RegularFixedDivisorKirwanValue F 0
        (fixedDivisorBorelLaurentEvaluation F b *
          Ring.inverse (localizedLambda F - (c : ℂ) • localizedZ F)) w := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let zc : A := (c : ℂ) • (LaurentPolynomial.T (1 : ℤ) : A)
  have hzc_center : zc ∈ Subalgebra.center ℂ A := by
    rw [Subalgebra.mem_center_iff]
    intro y
    show y * zc = zc * y
    dsimp only [zc]
    rw [Algebra.smul_def (c : ℂ) (LaurentPolynomial.T (1 : ℤ) : A)]
    calc y * (algebraMap ℂ A (c : ℂ) * LaurentPolynomial.T (1 : ℤ))
        = (y * algebraMap ℂ A (c : ℂ)) * LaurentPolynomial.T (1 : ℤ) := by rw [mul_assoc]
      _ = (algebraMap ℂ A (c : ℂ) * y) * LaurentPolynomial.T (1 : ℤ) := by
            rw [Algebra.commutes (c : ℂ) y]
      _ = algebraMap ℂ A (c : ℂ) * (y * LaurentPolynomial.T (1 : ℤ)) := by rw [mul_assoc]
      _ = algebraMap ℂ A (c : ℂ) * (LaurentPolynomial.T (1 : ℤ) * y) := by
            rw [LaurentPolynomial.T_mul]
      _ = (algebraMap ℂ A (c : ℂ) * LaurentPolynomial.T (1 : ℤ)) * y := by rw [mul_assoc]
  have hzc_unit : IsUnit zc := by
    have hcℂ : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have hcunitℂ : IsUnit (c : ℂ) := isUnit_iff_ne_zero.mpr hcℂ
    have hcunit : IsUnit (algebraMap ℂ A (c : ℂ)) := hcunitℂ.map (algebraMap ℂ A)
    have hT : IsUnit (LaurentPolynomial.T (1 : ℤ) : A) := LaurentPolynomial.isUnit_T 1
    have hprod : IsUnit (algebraMap ℂ A (c : ℂ) * LaurentPolynomial.T (1 : ℤ)) :=
      hcunit.mul hT
    dsimp only [zc]
    rw [Algebra.smul_def (c : ℂ) (LaurentPolynomial.T (1 : ℤ) : A)]
    exact hprod
  let zcenter : Subalgebra.center ℂ A := ⟨zc, hzc_center⟩
  let s : Polynomial (Subalgebra.center ℂ A) :=
    (Polynomial.C (-zcenter) : Polynomial (Subalgebra.center ℂ A)) + Polynomial.X
  let w : A := Ring.inverse (-zc) * b
  have hmap : s.map (Subalgebra.center ℂ A).val.toRingHom =
      Polynomial.C (-zc) + Polynomial.X := by
    dsimp only [s]
    rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
    rfl
  have hevzc : fixedDivisorBorelLaurentEvaluation F zc = (c : ℂ) • localizedZ F := by
    dsimp only [zc]
    rw [fixedDivisorBorelLaurentEvaluation_smul F (c : ℂ) (LaurentPolynomial.T (1 : ℤ))]
    have hT1 : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (1 : ℤ)) =
        localizedZ F := by
      have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
      simpa [localizedZ_def] using h
    rw [hT1]
  have hden_unit : IsUnit (localizedLambda F - (c : ℂ) • localizedZ F) :=
    isUnit_localizedLambda_sub_smul_localizedZ_int F c
  have hval0 : (Polynomial.C (-zc) + Polynomial.X).eval
      (((0 : Subalgebra.center ℂ A) : A)) = -zc := by
    rw [← Polynomial.eval₂_id]
    simp
  have hpb : (Polynomial.C b).eval (((0 : Subalgebra.center ℂ A) : A)) = b := by
    rw [← Polynomial.eval₂_id]
    simp
  refine ⟨w, (regularFixedDivisorKirwanValue_def F 0 _ w).mpr
    ⟨s, Polynomial.C b, ?_, ?_, ?_, ?_⟩⟩
  · rw [hmap, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X,
      map_neg, hevzc]
    have hsub : -((c : ℂ) • localizedZ F) + localizedLambda F =
        localizedLambda F - (c : ℂ) • localizedZ F := by abel
    rw [hsub]
    exact hden_unit
  · rw [hmap, hval0]
    exact (IsUnit.neg_iff zc).mpr hzc_unit
  · rw [hmap, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X,
      map_neg, hevzc, Polynomial.eval₂_C]
    have hsub : -((c : ℂ) • localizedZ F) + localizedLambda F =
        localizedLambda F - (c : ℂ) • localizedZ F := by abel
    rw [hsub]
    have hcomm := localizedLambda_sub_smul_localizedZ_comm F c
      (fixedDivisorBorelLaurentEvaluation F b)
    calc (localizedLambda F - (c : ℂ) • localizedZ F) *
          (fixedDivisorBorelLaurentEvaluation F b *
            Ring.inverse (localizedLambda F - (c : ℂ) • localizedZ F))
        = ((localizedLambda F - (c : ℂ) • localizedZ F) *
            fixedDivisorBorelLaurentEvaluation F b) *
              Ring.inverse (localizedLambda F - (c : ℂ) • localizedZ F) := by
            rw [mul_assoc]
      _ = (fixedDivisorBorelLaurentEvaluation F b *
            (localizedLambda F - (c : ℂ) • localizedZ F)) *
              Ring.inverse (localizedLambda F - (c : ℂ) • localizedZ F) := by
            rw [hcomm]
      _ = fixedDivisorBorelLaurentEvaluation F b *
            ((localizedLambda F - (c : ℂ) • localizedZ F) *
              Ring.inverse (localizedLambda F - (c : ℂ) • localizedZ F)) := by
            rw [mul_assoc]
      _ = fixedDivisorBorelLaurentEvaluation F b := by
            rw [Ring.mul_inverse_cancel _ hden_unit, mul_one]
  · rw [hmap, hval0, hpb]
    change (-zc) * (Ring.inverse (-zc) * b) = b
    rw [← mul_assoc, Ring.mul_inverse_cancel (-zc)
      ((IsUnit.neg_iff zc).mpr hzc_unit), one_mul]

/-- Each translated pole term of the `λ - k z` partial fraction presentation becomes a regular
Kirwan value at `0` after translation in `λ` by `+z` and multiplication by the `-1` Chern
multiplier. The value is `-b` at `k = 1` and `0` otherwise. -/
theorem regularFixedDivisorKirwanValue_translate_pole_term
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology F ℂ))ˣ)
      (_hunits : ∀ c, (units c).val.val =
        - localizedLambda F + (c : ℂ) • localizedZ F)
      (k : ℕ+)
      (_hk : IsUnit (localizedLambda F - (k.val : ℂ) • localizedZ F))
      (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      RegularFixedDivisorKirwanValue F 0
        ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology F ℂ))
            units (-1)).1.1 *
          localizedBorelTranslate F (fun _ _ => rfl) (-1)
            (fixedDivisorBorelLaurentEvaluation F b *
              Ring.inverse (localizedLambda F - (k.val : ℂ) • localizedZ F)))
        (if k.val = 1 then -b else 0) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro units hunits k hk b
  let B := LocalizedBorelLoopCohomology F ℂ
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let ev := fixedDivisorBorelLaurentEvaluation F
  let lam := localizedLambda F
  let z := localizedZ F
  let tr := localizedBorelTranslate F (fun _ _ => rfl) (-1)
  have hunits0 : (iritaniChernMultiplier (R := Subring.center B) units (-1)).1.1 =
      - lam := by
    rw [iritaniChernMultiplier_neg_one]
    have h0 := hunits 0
    simpa using h0
  have htr_z : tr z = z := by
    have hT1 : ev (LaurentPolynomial.T (1 : ℤ)) = z := by
      have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
      simpa [ev, z, localizedZ_def] using h
    rw [← hT1]
    exact (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F (-1)).1 _
  have htr_lam : tr lam = lam + z := by
    have h := (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F (-1)).2
    rw [show (((-1 : ℤ) : ℂ)) = (-1 : ℂ) by norm_num] at h
    have hneg : (-1 : ℂ) • localizedZ F = -localizedZ F := by
      module
    rw [hneg, sub_neg_eq_add] at h
    simpa [lam, z, tr] using h
  have htr_den : tr (lam - (k.val : ℂ) • z) =
      lam - (((k.val : ℤ) - 1 : ℤ) : ℂ) • z := by
    rw [map_sub, map_smul, htr_lam, htr_z]
    have hcast : (((k.val : ℤ) - 1 : ℤ) : ℂ) = (k.val : ℂ) - 1 := by
      norm_num
    rw [hcast]
    have hsub : lam + z - (k.val : ℂ) • z = lam - ((k.val : ℂ) - 1) • z := by
      module
    exact hsub
  have htrinv : tr (Ring.inverse (lam - (k.val : ℂ) • z)) =
      Ring.inverse (tr (lam - (k.val : ℂ) • z)) := by
    exact IsUnit.map_ringInverse tr.toRingHom hk
  have hterm : (iritaniChernMultiplier (R := Subring.center B) units (-1)).1.1 *
      tr (ev b * Ring.inverse (lam - (k.val : ℂ) • z)) =
      (- lam) * (ev b * Ring.inverse
        (lam - (((k.val : ℤ) - 1 : ℤ) : ℂ) • z)) := by
    rw [hunits0, map_mul, htrinv]
    have hev_fix : tr (ev b) = ev b :=
      (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F (-1)).1 b
    rw [hev_fix, htr_den]
  by_cases hk1 : k.val = 1
  · rw [if_pos hk1]
    have hzero : (((k.val : ℤ) - 1 : ℤ) : ℂ) = 0 := by
      rw [hk1]
      norm_num
    have heqterm : (iritaniChernMultiplier (R := Subring.center B) units (-1)).1.1 *
        tr (ev b * Ring.inverse (lam - (k.val : ℂ) • z)) = - ev b := by
      rw [hterm, hzero]
      simp only [zero_smul, sub_zero]
      have hlam_unit : IsUnit lam := isUnit_localizedLambda F
      have hcomm : lam * ev b = ev b * lam :=
        localizedLambda_comm_localizedBorel F (ev b)
      calc (- lam) * (ev b * Ring.inverse lam)
          = - (lam * (ev b * Ring.inverse lam)) :=
              neg_mul lam (ev b * Ring.inverse lam)
        _ = - ((lam * ev b) * Ring.inverse lam) := by rw [mul_assoc]
        _ = - ((ev b * lam) * Ring.inverse lam) := by rw [hcomm]
        _ = - (ev b * (lam * Ring.inverse lam)) := by rw [mul_assoc]
        _ = - ev b := by rw [Ring.mul_inverse_cancel _ hlam_unit, mul_one]
    rw [heqterm]
    have hreg := regularFixedDivisorKirwanValue_fixedDivisorBorelLaurentEvaluation F b
    have hregneg := regularFixedDivisorKirwanValue_smul F 0 (-1 : ℂ) hreg
    have hneg1 : (-1 : ℂ) • fixedDivisorBorelLaurentEvaluation F b =
        - fixedDivisorBorelLaurentEvaluation F b := by
      module
    have hneg2 : (-1 : ℂ) • b = -b := by
      module
    rw [hneg1, hneg2] at hregneg
    exact hregneg
  · rw [if_neg hk1]
    let c : ℤ := (k.val : ℤ) - 1
    have hc : c ≠ 0 := by
      dsimp only [c]
      omega
    have hcastc : (c : ℂ) = (k.val : ℂ) - 1 := by
      dsimp only [c]
      norm_num
    have hden_c : lam - (((k.val : ℤ) - 1 : ℤ) : ℂ) • z = lam - (c : ℂ) • z := by
      rw [hcastc]
    obtain ⟨w, hw⟩ := regularFixedDivisorKirwanValue_pole_ev F c hc b
    have hq := regularFixedDivisorKirwanValue_eval₂_mul F 0 (- Polynomial.X) hw
    have hq0 : ((- Polynomial.X).eval (((0 : Subalgebra.center ℂ A) : A))) * w = 0 := by
      have hpt : (((0 : Subalgebra.center ℂ A) : A)) = (0 : A) := by simp
      rw [hpt]
      simp
    have hq_eval : ((- Polynomial.X).eval₂ (fixedDivisorBorelLaurentEvaluation F)
        (localizedLambda F)) *
        ((fixedDivisorBorelLaurentEvaluation F) b *
          Ring.inverse (localizedLambda F - (c : ℂ) • localizedZ F)) =
        (- localizedLambda F) * ((fixedDivisorBorelLaurentEvaluation F) b *
          Ring.inverse (localizedLambda F - (c : ℂ) • localizedZ F)) := by
      rw [Polynomial.eval₂_neg, Polynomial.eval₂_X]
    rw [hq0, hq_eval] at hq
    rw [hterm, ← hden_c]
    exact hq

/-- If a localized Borel loop has a partial fraction presentation with denominators
`λ - k z`, then multiplying its `λ ↦ λ + z` translate by the `-1` Chern multiplier is regular
at `λ = 0`, and its value is minus the `k = 1` residue. -/
theorem regularFixedDivisorKirwanValue_translate_neg_one_of_partialFractions
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology F ℂ))ˣ)
      (_hunits : ∀ c, (units c).val.val =
        - localizedLambda F + (c : ℂ) • localizedZ F)
      (g : LocalizedBorelLoopCohomology F ℂ)
      (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (a : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      FixedDivisorBorelPartialFractionPresentation F
        (fun k => localizedLambda F - (k.val : ℂ) • localizedZ F) g p a →
      RegularFixedDivisorKirwanValue F 0
        ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology F ℂ))
            units (-1)).1.1 *
          localizedBorelTranslate F (fun _ _ => rfl) (-1) g)
        (- a (1 : ℕ+)) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro units hunits g p a hpres
  let B := LocalizedBorelLoopCohomology F ℂ
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let ev := fixedDivisorBorelLaurentEvaluation F
  let lam := localizedLambda F
  let tr := localizedBorelTranslate F (fun _ _ => rfl) (-1)
  let den : ℕ+ → B := fun k => lam - (k.val : ℂ) • localizedZ F
  obtain ⟨haunit, hfeq⟩ :=
    (fixedDivisorBorelPartialFractionPresentation_def F den g p a).mp hpres
  let poly : B := p.sum (fun n b => ev b * lam ^ n)
  let pole : B := a.sum (fun k b => ev b * Ring.inverse (den k))
  have hg : g = poly + pole := hfeq
  let qpoly : Polynomial A := Polynomial.X + Polynomial.C (LaurentPolynomial.T (1 : ℤ))
  let poly' : Polynomial A := p.sum (fun n b => Polynomial.C b * qpoly ^ n)
  have hqeval : qpoly.eval₂ ev lam = lam + localizedZ F := by
    dsimp only [qpoly]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    congr 1
    have hT1 : ev (LaurentPolynomial.T (1 : ℤ)) = localizedZ F := by
      have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
      simpa [ev, localizedZ_def] using h
    exact hT1
  have htr_poly : tr poly = poly'.eval₂ ev lam := by
    have h_eval : poly = p.eval₂ ev lam := (Polynomial.eval₂_eq_sum).symm
    have htr_eval : ∀ (q : Polynomial A) (x : B), tr (q.eval₂ ev x) = q.eval₂ ev (tr x) := by
      intro q x
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 =>
        rw [Polynomial.eval₂_add, map_add, h1, h2, Polynomial.eval₂_add]
      | monomial n b =>
        rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.eval₂_monomial]
        have hfix : tr (ev b) = ev b :=
          (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F (-1)).1 b
        rw [hfix]
    have htr_lam : tr lam = lam + localizedZ F := by
      have h := (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F (-1)).2
      rw [show (((-1 : ℤ) : ℂ)) = (-1 : ℂ) by norm_num] at h
      have hneg : (-1 : ℂ) • localizedZ F = -localizedZ F := by
        module
      rw [hneg, sub_neg_eq_add] at h
      simpa [lam, tr] using h
    let φ := Polynomial.eval₂RingHom' ev lam
      (fun a => (localizedLambda_comm_localizedBorel F (ev a)).symm)
    have hφ : ∀ s : Polynomial A, φ s = s.eval₂ ev lam := fun s => rfl
    have hφq : φ qpoly = lam + localizedZ F := by
      rw [hφ, hqeval]
    have hterm : ∀ (n : ℕ) (b : A),
        (Polynomial.C b * qpoly ^ n).eval₂ ev lam =
          ev b * (lam + localizedZ F) ^ n := by
      intro n b
      rw [← hφ, map_mul, map_pow]
      have hC : φ (Polynomial.C b) = ev b := by
        rw [hφ, Polynomial.eval₂_C]
      rw [hC, hφq]
    have hpoly'_eval : poly'.eval₂ ev lam =
        p.sum (fun n b => ev b * (lam + localizedZ F) ^ n) := by
      dsimp only [poly']
      rw [Polynomial.eval₂_sum]
      simp only [Polynomial.sum_def]
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm n (p.coeff n)
    calc tr poly = tr (p.eval₂ ev lam) := by rw [h_eval]
      _ = p.eval₂ ev (tr lam) := htr_eval p lam
      _ = p.eval₂ ev (lam + localizedZ F) := by rw [htr_lam]
      _ = p.sum (fun n b => ev b * (lam + localizedZ F) ^ n) :=
            Polynomial.eval₂_eq_sum
      _ = poly'.eval₂ ev lam := hpoly'_eval.symm
  let units0 := (iritaniChernMultiplier (R := Subring.center B) units (-1)).1.1
  have hunits0 : units0 = - lam := by
    dsimp only [units0]
    rw [iritaniChernMultiplier_neg_one]
    have h0 := hunits 0
    simpa using h0
  let q_poly : Polynomial A := (- Polynomial.X) * poly'
  have hreg_poly : RegularFixedDivisorKirwanValue F 0 (units0 * tr poly) 0 := by
    have hq0 : q_poly.eval (0 : A) = 0 := by
      rw [← Polynomial.eval₂_id]
      dsimp only [q_poly]
      rw [Polynomial.eval₂_mul_noncomm (RingHom.id A) (0 : A)
        (fun k => Commute.zero_right _)]
      simp
    have hqval : q_poly.eval₂ ev lam = units0 * tr poly := by
      dsimp only [q_poly]
      rw [Polynomial.eval₂_mul_noncomm ev lam (fun k =>
        (localizedLambda_comm_localizedBorel F (ev (poly'.coeff k))).symm)]
      rw [htr_poly, hunits0, Polynomial.eval₂_neg, Polynomial.eval₂_X]
    have h := regularFixedDivisorKirwanValue_eval₂_polynomial_lambda F q_poly
    rw [hqval, hq0] at h
    exact h
  have htr_pole : tr pole =
      a.sum (fun k b => tr (ev b * Ring.inverse (den k))) := by
    dsimp only [pole]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
  have htr_term_reg : ∀ k ∈ a.support,
      RegularFixedDivisorKirwanValue F 0
        (units0 * tr (ev (a k) * Ring.inverse (den k)))
        (if k.val = 1 then - a k else 0) := by
    intro k hk
    have h := regularFixedDivisorKirwanValue_translate_pole_term F units hunits k
      (haunit k hk) (a k)
    simpa [units0, tr, den, ev, lam] using h
  have hreg_poles_sum :
      RegularFixedDivisorKirwanValue F 0
        (∑ k ∈ a.support, units0 * tr (ev (a k) * Ring.inverse (den k)))
        (∑ k ∈ a.support, (if k.val = 1 then - a k else 0)) := by
    refine regularFixedDivisorKirwanValue_finset_sum F 0 (a.support)
      (fun k => units0 * tr (ev (a k) * Ring.inverse (den k)))
      (fun k => if k.val = 1 then - a k else 0) ?_
    intro k hk
    exact htr_term_reg k hk
  have hsum_elem : units0 * tr pole =
      ∑ k ∈ a.support, units0 * tr (ev (a k) * Ring.inverse (den k)) := by
    rw [htr_pole]
    change units0 * (∑ k ∈ a.support,
      tr (ev (a k) * Ring.inverse (den k))) =
      ∑ k ∈ a.support, units0 * tr (ev (a k) * Ring.inverse (den k))
    rw [Finset.mul_sum]
  have hsum_val : (∑ k ∈ a.support, (if k.val = 1 then - a k else 0)) =
      - a (1 : ℕ+) := by
    classical
    by_cases hm : (1 : ℕ+) ∈ a.support
    · rw [Finset.sum_eq_single (1 : ℕ+)]
      · simp
      · intro k hk hkne
        have hkv : k.val ≠ 1 := by
          intro h
          exact hkne (PNat.coe_injective (by simpa using h))
        rw [ite_eq_right hkv]
      · intro h
        exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · have hzero : a (1 : ℕ+) = 0 :=
          Finsupp.notMem_support_iff.mp hm
        rw [hzero, neg_zero]
      · intro k hk
        have hkne : k ≠ (1 : ℕ+) := fun h => hm (h ▸ hk)
        have hkv : k.val ≠ 1 := by
          intro h
          exact hkne (PNat.coe_injective (by simpa using h))
        rw [ite_eq_right hkv]
  have hreg_poles : RegularFixedDivisorKirwanValue F 0 (units0 * tr pole)
      (- a (1 : ℕ+)) := by
    rw [← hsum_elem, hsum_val] at hreg_poles_sum
    exact hreg_poles_sum
  have hgoal_eq : units0 * tr g = units0 * tr poly + units0 * tr pole := by
    rw [hg, map_add, mul_add]
  have hreg_all : RegularFixedDivisorKirwanValue F 0
      (units0 * tr poly + units0 * tr pole)
      ((0 : A) + (- a (1 : ℕ+))) :=
    regularFixedDivisorKirwanValue_add F 0 hreg_poly hreg_poles
  rw [zero_add] at hreg_all
  rw [hgoal_eq]
  exact hreg_all

end HodgeAtoms
