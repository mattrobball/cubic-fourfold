module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.«def».iritani.iritani_fixed_divisor_pullback
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.poly_loop_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.laurent_evaluation
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.divisor_derivative.borel_loop_C_mul
public import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- The loop parameter `z` is a unit in the localized Borel loop cohomology. -/
theorem isUnit_localizedZ (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    IsUnit (localizedZ F) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have hp_mem : (MvPolynomial.X false : MvPolynomial Bool ℂ) ∈
      Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨MvPolynomial.X_ne_zero false, 1,
      MvPolynomial.isHomogeneous_X ℂ false⟩
  have hp_unit :
      IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X false)) :=
    IsLocalization.map_units (HomogeneousParameterLocalization ℂ) ⟨_, hp_mem⟩
  have h := IsUnit.map
    (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)) hp_unit
  rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ),
    ← localizedZ_def F] at h
  exact h

/-- The Laurent evaluation sends a nonnegative loop monomial `T n` to `z ^ n`. -/
theorem fixedDivisorBorelLaurentEvaluation_T_nat (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ n : ℕ, fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (n : ℤ)) =
      (localizedZ F) ^ n := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro n
  rw [(fixedDivisorBorelLaurentEvaluation_spec F).2.2 n, localizedZ_def]

/-- The Laurent evaluation is complex-linear on constant Laurent polynomials. -/
theorem fixedDivisorBorelLaurentEvaluation_C_scalar (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ r : ℂ, fixedDivisorBorelLaurentEvaluation F
      (LaurentPolynomial.C (r • (1 : OrdinaryCohomologyRing F ℂ))) =
      r • (1 : LocalizedBorelLoopCohomology F ℂ) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro r
  rw [(fixedDivisorBorelLaurentEvaluation_spec F).1]
  change embedOrdinaryToLocalized F (r • (1 : OrdinaryCohomologyRing F ℂ)) = r • 1
  rw [map_smul, map_one]

/-- The Laurent evaluation sends `T (-1)` to the inverse of the loop parameter `z`. -/
theorem fixedDivisorBorelLaurentEvaluation_T_neg_one (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (-1)) =
      Ring.inverse (localizedZ F) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have h1 : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T ((1 : ℕ) : ℤ)) =
      localizedZ F := by
    rw [fixedDivisorBorelLaurentEvaluation_T_nat F 1, pow_one]
  have hmul : (LaurentPolynomial.T (-1) * LaurentPolynomial.T ((1 : ℕ) : ℤ) :
      LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num
  have hprod : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (-1)) *
      localizedZ F = 1 := by
    rw [← h1, ← map_mul, hmul, map_one]
  have hzl_unit : IsUnit (localizedZ F) := isUnit_localizedZ F
  calc fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (-1))
      = fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (-1)) *
          (localizedZ F * Ring.inverse (localizedZ F)) := by
          rw [Ring.mul_inverse_cancel _ hzl_unit, mul_one]
    _ = (fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (-1)) * localizedZ F) *
          Ring.inverse (localizedZ F) := by rw [mul_assoc]
    _ = Ring.inverse (localizedZ F) := by rw [hprod, one_mul]

/-- The expansion at infinity of `T k` under the Laurent evaluation is the coefficient
sequence supported at `k`. -/
theorem fixedDivisorBorelLaurentEvaluation_T_expansion (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ k : ℤ, BorelLoopExpansionAtInfinity F ℂ
      (fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T k))
      (fun i => if i = k then 1 else 0) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro k
  have htriv : ∀ (t : ℂˣ) (x : F), t • x = x := fun _ _ => rfl
  by_cases hk : 0 ≤ k
  · let m := k.toNat
    have hkm : k = (m : ℤ) := (Int.toNat_of_nonneg hk).symm
    rw [hkm]
    have hZm : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (m : ℤ)) =
        (localizedZ F) ^ m := fixedDivisorBorelLaurentEvaluation_T_nat F m
    have hZ : localizedZ F = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (Polynomial.X : BorelLoopCohomologyRing F ℂ) := by
      let lam : Subring.center (BorelCohomologyRing F ℂ) :=
        ⟨borelLambda F ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm F ℂ x).symm⟩
      rw [localizedZ_def F, Algebra.TensorProduct.algebraMap_apply,
        ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
        ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (borelLoopParamCenterHom F lam (MvPolynomial.X false)).1 = _
      rw [borelLoopParamCenterHom_X_false]
    let d1 : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
      ⟨1, one_mem _⟩
    have hv : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (m : ℤ)) =
        Localization.mk 1 d1 ⊗ₜ[MvPolynomial Bool ℂ]
          ((Polynomial.X : BorelLoopCohomologyRing F ℂ) ^ m) := by
      rw [hZm, hZ, Algebra.TensorProduct.tmul_pow]
      congr 1
      rw [one_pow]
      simp [d1]
    refine (borelLoopExpansionAtInfinity_iff F ℂ _ _).mpr ?_
    refine ⟨⟨(m : ℤ), fun i hi => by rw [ite_eq_right (show ¬ i = (m : ℤ) by omega)]⟩,
      d1, Polynomial.X ^ m, ?_, hv, ?_⟩
    · intro b' hb' h0 i
      have hconv1 : ((algebraMap (MvPolynomial Bool ℂ)
            (BorelLoopCohomologyRing F ℂ)) d1.val).sum
            (fun j c => c * b' (i - (j : ℤ))) = b' i := by
        have hd1 : (d1 : MvPolynomial Bool ℂ) = 1 := rfl
        rw [hd1, map_one, ← Polynomial.C_1,
          Polynomial.sum_C_index (f := fun j c => c * b' (i - (j : ℤ))) (by simp)]
        simp
      have hi := h0 i
      rw [hconv1] at hi
      exact hi
    · intro i
      have hconv1 : ((algebraMap (MvPolynomial Bool ℂ)
            (BorelLoopCohomologyRing F ℂ)) d1.val).sum
            (fun j c => c * (fun i => if i = (m : ℤ) then
              (1 : BorelCohomologyRing F ℂ) else 0) (i - (j : ℤ))) =
            if i = (m : ℤ) then 1 else 0 := by
        have hd1 : (d1 : MvPolynomial Bool ℂ) = 1 := rfl
        rw [hd1, map_one, ← Polynomial.C_1,
          Polynomial.sum_C_index (f := fun j c => c * (fun i => if i = (m : ℤ) then
            (1 : BorelCohomologyRing F ℂ) else 0) (i - (j : ℤ))) (by simp)]
        simp
      rw [hconv1]
      have hr : (if 0 ≤ i then
          (Polynomial.X ^ m : Polynomial (BorelCohomologyRing F ℂ)).coeff i.toNat else 0) =
          if i = (m : ℤ) then 1 else 0 := by
        by_cases hi : 0 ≤ i
        · rw [ite_eq_left hi]
          have hcast : i.toNat = m ↔ i = (m : ℤ) := by
            constructor
            · intro h; rw [← Int.toNat_of_nonneg hi, h]
            · intro h; rw [h, Int.toNat_of_nonneg (by omega)]
          rw [Polynomial.coeff_X_pow]
          by_cases him : i = (m : ℤ)
          · rw [ite_eq_left (hcast.mpr him), ite_eq_left him]
          · rw [ite_eq_right (fun h => him (hcast.mp h)), ite_eq_right him]
        · rw [ite_eq_right hi, ite_eq_right (by omega)]
      rw [hr]
  · have hk' : k < 0 := lt_of_not_ge hk
    let m := (-k).toNat
    have hkm : k = -((m : ℕ) : ℤ) := by
      have h1 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      omega
    rw [hkm]
    have hpow_mem : (MvPolynomial.X false) ^ m ∈
        Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
      Submonoid.subset_closure
        ⟨pow_ne_zero m (MvPolynomial.X_ne_zero false), m,
          MvPolynomial.isHomogeneous_X_pow false m⟩
    let sDen : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
      ⟨(MvPolynomial.X false) ^ m, hpow_mem⟩
    have hu_eq : ((zHomogUnit ^ (-((m : ℕ) : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
        HomogeneousParameterLocalization ℂ) = Localization.mk 1 sDen := by
      have hx : ((zHomogUnit ^ ((m : ℕ) : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
          HomogeneousParameterLocalization ℂ) =
          Localization.mk ((MvPolynomial.X false) ^ m) 1 := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, zHomogUnit_val, ← map_pow,
          ← Localization.mk_one_eq_algebraMap]
      have ha : ((zHomogUnit ^ (-((m : ℕ) : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) *
          ((zHomogUnit ^ ((m : ℕ) : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) = 1 := by
        rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      have hb : Localization.mk 1 sDen *
          ((zHomogUnit ^ ((m : ℕ) : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) = 1 := by
        rw [hx, Localization.mk_mul]
        simp [sDen]
      have hxb : (((zHomogUnit ^ ((m : ℕ) : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ)) * Localization.mk 1 sDen = 1 := by
        rw [mul_comm]; exact hb
      calc ((zHomogUnit ^ (-((m : ℕ) : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ)
          = (((zHomogUnit ^ (-((m : ℕ) : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) * 1) := (mul_one _).symm
        _ = (((zHomogUnit ^ (-((m : ℕ) : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) *
            ((((zHomogUnit ^ ((m : ℕ) : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ)) * Localization.mk 1 sDen)) := by
              rw [hxb]
        _ = ((((zHomogUnit ^ (-((m : ℕ) : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) *
            ((zHomogUnit ^ ((m : ℕ) : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ)) * Localization.mk 1 sDen) :=
              (mul_assoc _ _ _).symm
        _ = Localization.mk 1 sDen := by rw [ha, one_mul]
    have hsl : fixedDivisorBorelLaurentEvaluation F
        (LaurentPolynomial.T (-((m : ℕ) : ℤ))) =
        Localization.mk 1 sDen ⊗ₜ[MvPolynomial Bool ℂ]
          (1 : BorelLoopCohomologyRing F ℂ) := by
      rw [fixedDivisorBorelLaurentEvaluation_T F (-((m : ℕ) : ℤ)),
        Algebra.TensorProduct.algebraMap_apply]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [hu_eq]
    refine (borelLoopExpansionAtInfinity_iff F ℂ _ _).mpr ?_
    refine ⟨⟨-((m : ℕ) : ℤ), fun i hi => by
      rw [ite_eq_right (show ¬ i = -((m : ℕ) : ℤ) by omega)]⟩, sDen,
      (1 : BorelLoopCohomologyRing F ℂ), ?_, hsl, ?_⟩
    · intro b' hb' h0 i
      exact borelLoop_conv_eq_zero_of_trivial F htriv sDen.val
        (pow_ne_zero m (MvPolynomial.X_ne_zero false)) b' hb' h0 i
    · intro i
      have hsval : (algebraMap (MvPolynomial Bool ℂ)
          (BorelLoopCohomologyRing F ℂ)) sDen.val =
          (Polynomial.X : Polynomial (BorelCohomologyRing F ℂ)) ^ m := by
        change algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
          ((MvPolynomial.X false) ^ m) = _
        rw [map_pow, borelLoopAlgebra_algebraMap_X_false (R := ℂ) F]
      have hconv1 : ((algebraMap (MvPolynomial Bool ℂ)
            (BorelLoopCohomologyRing F ℂ)) sDen.val).sum
            (fun j c => c * (fun i => if i = -((m : ℕ) : ℤ) then
              (1 : BorelCohomologyRing F ℂ) else 0) (i - (j : ℤ))) =
            if i = 0 then 1 else 0 := by
        rw [hsval, Polynomial.X_pow_eq_monomial,
          Polynomial.sum_monomial_index _ _ (by simp)]
        simp only [one_mul]
        by_cases hi : i = 0
        · subst hi
          simp
        · have hne : i - (m : ℤ) ≠ -((m : ℕ) : ℤ) := by omega
          rw [ite_eq_right hne, ite_eq_right hi]
      rw [hconv1]
      have hr : (if 0 ≤ i then
          (1 : Polynomial (BorelCohomologyRing F ℂ)).coeff i.toNat else 0) =
          if i = 0 then 1 else 0 := by
        by_cases hi : 0 ≤ i
        · rw [ite_eq_left hi]
          have hcast : i.toNat = 0 ↔ i = 0 := by
            constructor
            · intro h
              have h2 : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
              omega
            · intro h; rw [h]; simp
          rw [Polynomial.coeff_one]
          by_cases hi0 : i = 0
          · rw [ite_eq_left (hcast.mpr hi0), ite_eq_left hi0]
          · rw [ite_eq_right (fun h => hi0 (hcast.mp h)), ite_eq_right hi0]
        · rw [ite_eq_right hi, ite_eq_right (by omega)]
      rw [hr]

/-- The Laurent evaluation of a Laurent polynomial expands at infinity coefficientwise in its
Laurent coefficients. -/
theorem fixedDivisorBorelLaurentEvaluation_expansion (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      BorelLoopExpansionAtInfinity F ℂ (fixedDivisorBorelLaurentEvaluation F b)
        (fun i => ordinaryToBorelCohomology F (fun _ _ => rfl) (b.coeff i)) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have htriv : ∀ (t : ℂˣ) (x : F), t • x = x := fun _ _ => rfl
  intro b
  induction b using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      have hseq : (fun i => ordinaryToBorelCohomology F htriv ((p + q).coeff i)) =
          fun i => ordinaryToBorelCohomology F htriv (p.coeff i) +
            ordinaryToBorelCohomology F htriv (q.coeff i) := by
        funext i
        rw [show (p + q).coeff i = p.coeff i + q.coeff i by simp, map_add]
      rw [map_add, hseq]
      exact borelLoopExpansionAtInfinity_add F ℂ hp hq
  | C_mul_T n a =>
      have hembed : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.C a) =
          borelLoopToRational F (Polynomial.C
            (ordinaryToBorelCohomology F htriv a)) := by
        rw [(fixedDivisorBorelLaurentEvaluation_spec F).1,
          (embedOrdinaryToLocalized_spec).1 F a,
          (trivialActionLocalizedHom_spec F htriv).1,
          borelLoopToRational_apply]
      have hT := fixedDivisorBorelLaurentEvaluation_T_expansion F n
      have hmul := borelLoopExpansionAtInfinity_C_mul F
        (ordinaryToBorelCohomology F htriv a) hT
      have hloop_eq : fixedDivisorBorelLaurentEvaluation F
          (LaurentPolynomial.C a * LaurentPolynomial.T n) =
          borelLoopToRational F (Polynomial.C (ordinaryToBorelCohomology F htriv a)) *
            fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T n) := by
        rw [map_mul, hembed]
      have hseq : (fun i => ordinaryToBorelCohomology F htriv
          ((LaurentPolynomial.C a * LaurentPolynomial.T n).coeff i)) =
          fun i => ordinaryToBorelCohomology F htriv a * (if i = n then 1 else 0) := by
        funext i
        rw [LaurentPolynomial.coeff_C_mul_T]
        by_cases hi : n = i
        · rw [ite_eq_left hi, ite_eq_left hi.symm, mul_one]
        · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.symm), mul_zero, map_zero]
      rw [hloop_eq, hseq]
      exact hmul

/-- Division by one negative shifted pole `λ - n z` lowers the expansion sequence by one
shift and clears one pole. -/
theorem pole_division_expansion (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (n : ℕ), 0 < n → ∀ (a : ℤ → BorelCohomologyRing F ℂ),
      (∃ B : ℤ, ∀ i, B < i → a i = 0) →
      ∀ v, BorelLoopExpansionAtInfinity F ℂ v
        (fun i => ((n : ℕ) : ℂ) • a (i - 1) - borelLambda F ℂ * a i) →
      BorelLoopExpansionAtInfinity F ℂ
        (-(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F)) * v) a := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro n hn a hb v hv
  have htriv : ∀ (t : ℂˣ) (x : F), t • x = x := fun _ _ => rfl
  let D := Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
  let q : MvPolynomial Bool ℂ :=
    MvPolynomial.C ((n : ℕ) : ℂ) * MvPolynomial.X false - MvPolynomial.X true
  have hq_hom : q.IsHomogeneous 1 := by
    have h1 : (MvPolynomial.C ((n : ℕ) : ℂ) * MvPolynomial.X false).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X (R := ℂ) false).C_mul ((n : ℕ) : ℂ)
    have h2 : (MvPolynomial.C (-1 : ℂ) * MvPolynomial.X true).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X (R := ℂ) true).C_mul (-1 : ℂ)
    have hq_eq : q = MvPolynomial.C ((n : ℕ) : ℂ) * MvPolynomial.X false +
        MvPolynomial.C (-1 : ℂ) * MvPolynomial.X true := by
      simp [q, sub_eq_add_neg]
    rw [hq_eq]
    exact h1.add h2
  have hq_ne : q ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval
      (fun b : Bool => if b then (0 : ℂ) else (1 : ℂ))) h0
    simp [q] at heval
    have hnC : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    exact hnC (by exact_mod_cast heval)
  let t : D := ⟨q, Submonoid.subset_closure ⟨hq_ne, 1, hq_hom⟩⟩
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv_eq, hconv⟩ :=
    (borelLoopExpansionAtInfinity_iff F ℂ v
      (fun i => ((n : ℕ) : ℂ) • a (i - 1) - borelLambda F ℂ * a i)).mp hv
  have hq_conv : ∀ i : ℤ,
      ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) q).sum
        (fun j c => c * a (i - (j : ℤ))) =
      ((n : ℕ) : ℂ) • a (i - 1) - borelLambda F ℂ * a i := by
    intro i
    have hXtrue : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        (MvPolynomial.X true) = Polynomial.C (borelLambda F ℂ) :=
      borelLoopParamCenterHom_X_true F
        ⟨borelLambda F ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm F ℂ x).symm⟩
    have hXfalse : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        (MvPolynomial.X false) = (Polynomial.X : Polynomial (BorelCohomologyRing F ℂ)) :=
      borelLoopAlgebra_algebraMap_X_false (R := ℂ) F
    have hC : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        (MvPolynomial.C ((n : ℕ) : ℂ)) =
        Polynomial.C (algebraMap ℂ (BorelCohomologyRing F ℂ) ((n : ℕ) : ℂ)) :=
      borelLoopAlgebra_algebraMap_C (R := ℂ) F _
    have hqmap : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) q =
        Polynomial.monomial 1 (algebraMap ℂ (BorelCohomologyRing F ℂ) ((n : ℕ) : ℂ)) +
          Polynomial.C (-(borelLambda F ℂ)) := by
      dsimp only [q]
      rw [map_sub, map_mul, hC, hXfalse, hXtrue,
        Polynomial.C_mul_X_eq_monomial, Polynomial.C_neg, ← sub_eq_add_neg]
    rw [hqmap,
      Polynomial.sum_add_index _ _ _ (fun j => by simp) (fun m c d => by simp [add_mul]),
      Polynomial.sum_monomial_index _ _ (by simp),
      Polynomial.sum_C_index (f := fun j c => c * a (i - (j : ℤ))) (by simp)]
    have hsmul : (algebraMap ℂ (BorelCohomologyRing F ℂ) ((n : ℕ) : ℂ)) *
        a (i - ((1 : ℕ) : ℤ)) = ((n : ℕ) : ℂ) • a (i - 1) := by
      have h1 : ((1 : ℕ) : ℤ) = (1 : ℤ) := Nat.cast_one
      rw [h1]
      exact (Algebra.smul_def (R := ℂ) (A := BorelCohomologyRing F ℂ) _ _).symm
    have hneg : (-borelLambda F ℂ) * a (i - ((0 : ℕ) : ℤ)) =
        -(borelLambda F ℂ * a i) := by
      have h0 : ((0 : ℕ) : ℤ) = (0 : ℤ) := Nat.cast_zero
      rw [h0, sub_zero]
      exact neg_mul _ _
    rw [hsmul, hneg]
    exact (sub_eq_add_neg _ _).symm
  let s' : D := ⟨s.val * t.val, mul_mem s.2 t.2⟩
  have hconv' : ∀ i : ℤ,
      ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s'.val).sum
        (fun j c => c * a (i - (j : ℤ))) =
      if 0 ≤ i then p.coeff i.toNat else 0 := by
    intro i
    have hst : s'.val = t.val * s.val := by
      change s.val * t.val = t.val * s.val
      exact mul_comm _ _
    rw [hst, borelLoopExpansionAtInfinity_conv_assoc F ℂ t s a i]
    have hinner : ∀ j : ℕ,
        ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) t.val).sum
          (fun k d => d * a ((i - (j : ℤ)) - (k : ℤ))) =
        (fun i => ((n : ℕ) : ℂ) • a (i - 1) - borelLambda F ℂ * a i) (i - (j : ℤ)) := by
      intro j
      exact hq_conv (i - (j : ℤ))
    have hsum : ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s.val).sum
          (fun j c => c * (((algebraMap (MvPolynomial Bool ℂ)
            (BorelLoopCohomologyRing F ℂ)) t.val).sum
            (fun k d => d * a ((i - (j : ℤ)) - (k : ℤ))))) =
        ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s.val).sum
          (fun j c => c * (fun i => ((n : ℕ) : ℂ) • a (i - 1) -
            borelLambda F ℂ * a i) (i - (j : ℤ))) := by
      have hfun : (fun (j : ℕ) (c : BorelCohomologyRing F ℂ) => c * (((algebraMap (MvPolynomial Bool ℂ)
            (BorelLoopCohomologyRing F ℂ)) t.val).sum
            (fun k d => d * a ((i - (j : ℤ)) - (k : ℤ))))) =
          (fun (j : ℕ) (c : BorelCohomologyRing F ℂ) =>
            c * (fun i => ((n : ℕ) : ℂ) • a (i - 1) -
              borelLambda F ℂ * a i) (i - (j : ℤ))) := by
        funext j c
        rw [hinner j]
      exact congrArg (fun f => ((algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing F ℂ)) s.val).sum f) hfun
    rw [hsum, hconv i]
  have hC_scalar : ∀ (r : ℂ),
      algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (MvPolynomial.C r) = algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) r := by
    intro r
    rw [MvPolynomial.C_eq_algebraMap,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)]
  have hmapq : algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) q =
      -(localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) := by
    dsimp only [q]
    rw [map_sub, map_mul, hC_scalar, (localizedLambda_def F).symm,
      (localizedZ_def F).symm]
    have hsm : algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) ((n : ℕ) : ℂ) *
        localizedZ F = ((n : ℕ) : ℂ) • localizedZ F := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hsm, neg_sub]
  have hq_mul : algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) q *
      (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p) = v := by
    rw [Algebra.TensorProduct.algebraMap_apply']
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_mul]
    have hq_borel : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) q * p =
        t.val • p := by
      change algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) t.val * p = t.val • p
      exact (Algebra.smul_def t.val p).symm
    rw [hq_borel]
    rw [borelLoopExpansionAtInfinity_mk_smul_eq F ℂ s t p, hv_eq]
  have hx_unit : IsUnit (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) := by
    have h := isUnit_neg_localizedLambda_add_smul_localizedZ F 0 (n : ℤ)
    have hneg : (-1 : ℂ) • localizedLambda F = -localizedLambda F :=
      neg_one_smul (R := ℂ) (localizedLambda F)
    have heq : ((-1 : ℂ) • localizedLambda F +
        (((0 + (n : ℤ) : ℤ) : ℂ)) • localizedZ F)
        = -(localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) := by
      rw [zero_add, Int.cast_natCast, hneg]
      abel
    rw [heq] at h
    simpa using h.neg
  have hx_mul : (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
      (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p) = -v := by
    have h := hq_mul
    rw [hmapq] at h
    have hneg : (-(localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F)) *
        (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p) =
        -((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
          (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)) :=
      neg_mul (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F)
        (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)
    rw [hneg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hv_eq' : v = -((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
      (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)) := by
    rw [hx_mul, neg_neg]
  have hM_eq : -(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F)) * v =
      Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p := by
    have hstep1 : -(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F)) *
          (-((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p))) =
        -(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
          (-((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)))) :=
      neg_mul (Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F))
        (-((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)))
    have hstep2 : Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
          (-((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p))) =
        -(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
          ((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p))) :=
      mul_neg (Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F))
        ((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p))
    have hnegneg : -(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
          (-((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)))) =
        Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
          ((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)) := by
      rw [hstep2, neg_neg]
    calc -(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F)) * v
        = -(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F)) *
            (-((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
              (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p))) := by rw [hv_eq']
      _ = -(Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (-((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
              (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)))) := hstep1
      _ = Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            ((localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
              (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p)) := hnegneg
      _ = (Ring.inverse (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) *
            (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F)) *
              (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p) := (mul_assoc _ _ _).symm
      _ = Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p := by
        rw [Ring.inverse_mul_cancel (localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) hx_unit,
          one_mul]
  have hs_ne : s.val ≠ 0 := by
    have hle : D ≤ nonZeroDivisors (MvPolynomial Bool ℂ) :=
      Submonoid.closure_le.mpr fun x hx => mem_nonZeroDivisors_of_ne_zero hx.1
    exact nonZeroDivisors.ne_zero (hle s.2)
  have hs'_ne : s'.val ≠ 0 := by
    change s.val * t.val ≠ 0
    exact mul_ne_zero hs_ne hq_ne
  refine (borelLoopExpansionAtInfinity_iff F ℂ _ _).mpr ?_
  refine ⟨⟨hb.choose, fun i hi => ?_⟩, s', p, ?_, hM_eq, hconv'⟩
  · exact hb.choose_spec i hi
  · intro b' hb' h0 i
    exact borelLoop_conv_eq_zero_of_trivial F htriv s'.val hs'_ne b' hb' h0 i

end HodgeAtoms
