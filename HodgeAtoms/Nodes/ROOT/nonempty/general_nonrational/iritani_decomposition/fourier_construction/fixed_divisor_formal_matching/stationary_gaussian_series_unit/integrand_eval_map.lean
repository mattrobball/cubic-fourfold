module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse

public section

namespace HodgeAtoms

/-- Evaluation at a root commutes with taking the `t`-coefficients of the one-root
integrand with exponent shift `0` and factor `1`: mapping the formal-root integrand's
coefficients by evaluation at `ρ` gives the integrand at `ρ`. -/
@[blueprint "stationary_gaussian_series_unit.moment_root_independence.integrand_eval_map"]
theorem weightedStationaryIntegrand_eval_map {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (k : ℕ) :
    (PowerSeries.coeff k
      (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
        (Units.map Polynomial.C.toMonoidHom z)
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) 0 1)).map (Polynomial.evalRingHom ρ) =
      PowerSeries.coeff k
        (weightedStationaryIntegrand (w : ℚ) 1 ρ z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) 0 1) := by
  -- General substitution commutes with coefficient ring homomorphisms in a tower.
  have map_subst_gen : ∀ {A B A' B' : Type u_1} [CommRing A] [CommRing B] [CommRing A']
      [CommRing B'] [Algebra A' A] [Algebra B' B] (Φ : A →+* B) (ψ : A' →+* B')
      (hcomm : ∀ x : A', Φ (algebraMap A' A x) = algebraMap B' B (ψ x))
      (a : PowerSeries A) (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries A'),
      PowerSeries.map Φ (PowerSeries.subst a f) =
        PowerSeries.subst (PowerSeries.map Φ a) (PowerSeries.map ψ f) := by
    intro A B A' B' _ _ _ _ _ _ Φ ψ hcomm a ha f
    have haH : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
    have haH' : PowerSeries.HasSubst (PowerSeries.map Φ a) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by
        show PowerSeries.constantCoeff (PowerSeries.map Φ a) = 0
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, ha, map_zero])
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' haH, PowerSeries.coeff_subst' haH',
      map_finsum Φ (PowerSeries.coeff_subst_finite' haH f n)]
    refine finsum_congr fun d => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm, ← map_pow,
      PowerSeries.coeff_map, PowerSeries.coeff_map]
  -- The same commutation for a series over `ℚ` substituted into an algebra over `ℚ`.
  have map_subst_genQ : ∀ {A B : Type u_1} {B' : Type} [CommRing A] [CommRing B]
      [CommRing B'] [Algebra ℚ A] [Algebra B' B] (Φ : A →+* B) (ψ : ℚ →+* B')
      (hcomm : ∀ q : ℚ, Φ (algebraMap ℚ A q) = algebraMap B' B (ψ q))
      (a : PowerSeries A) (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries ℚ),
      PowerSeries.map Φ (PowerSeries.subst a f) =
        PowerSeries.subst (PowerSeries.map Φ a) (PowerSeries.map ψ f) := by
    intro A B B' _ _ _ _ _ Φ ψ hcomm a ha f
    have haH : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
    have haH' : PowerSeries.HasSubst (PowerSeries.map Φ a) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by
        show PowerSeries.constantCoeff (PowerSeries.map Φ a) = 0
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, ha, map_zero])
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' haH, PowerSeries.coeff_subst' haH',
      map_finsum Φ (PowerSeries.coeff_subst_finite' haH f n)]
    refine finsum_congr fun d => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm, ← map_pow,
      PowerSeries.coeff_map, PowerSeries.coeff_map]
  have hmapBinom : ∀ {A B : Type u_1} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
      (φ : A →+* B) (r : ℚ),
      PowerSeries.map φ (PowerSeries.binomialSeries A r) =
        PowerSeries.binomialSeries B r := by
    intro A B _ _ _ _ φ r
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, Algebra.smul_def,
      map_mul, map_one, RingHom.map_rat_algebraMap]
  -- The lifted unit over `Polynomial R` and its inverse, as constant polynomials.
  have hzSval : ((Units.map Polynomial.C.toMonoidHom z : (Polynomial R)ˣ) : Polynomial R) =
      Polynomial.C (z : R) := by simp
  have hzSinvval : (((Units.map Polynomial.C.toMonoidHom z)⁻¹ : (Polynomial R)ˣ) :
      Polynomial R) = Polynomial.C (((z⁻¹ : Rˣ) : R)) := by simp
  -- Normal-factor naturality.
  have hNF : PowerSeries.map (Polynomial.evalRingHom ρ)
      (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
        (Units.map Polynomial.C.toMonoidHom z)) =
      weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z := by
    have hqw : (Polynomial.evalRingHom ρ)
        (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) =
        algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ) := RingHom.map_rat_algebraMap _ _
    have haInvMap : PowerSeries.map (Polynomial.evalRingHom ρ)
        (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) =
        PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X := by
      rw [map_mul, PowerSeries.map_C, PowerSeries.map_X, hqw]
    have hyMap : PowerSeries.map (Polynomial.evalRingHom ρ)
        (PowerSeries.C Polynomial.X *
          (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
            PowerSeries.X)) =
        PowerSeries.C ρ *
          (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) := by
      have hX : (Polynomial.evalRingHom ρ) Polynomial.X = ρ := by simp
      rw [map_mul, PowerSeries.map_C, hX, haInvMap]
    have hy0 : PowerSeries.constantCoeff
        (PowerSeries.C Polynomial.X *
          (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
            PowerSeries.X) : PowerSeries (Polynomial R)) = 0 := by
      simp only [map_mul, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
        mul_zero, zero_mul]
    have hroot0 : PowerSeries.constantCoeff
        (PowerSeries.C (-Polynomial.X * (((Units.map Polynomial.C.toMonoidHom z)⁻¹ :
            (Polynomial R)ˣ) : Polynomial R)) *
          PowerSeries.subst
            (PowerSeries.C Polynomial.X *
              (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                PowerSeries.X))
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else
                (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) :
          PowerSeries (Polynomial R)) = 0 := by
      have hlog0 : PowerSeries.constantCoeff
          (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (0 : ℚ) else
              (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp
      have hcc : PowerSeries.constantCoeff
          (PowerSeries.subst
            (PowerSeries.C Polynomial.X *
              (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                PowerSeries.X))
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else
                (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) :
            PowerSeries (Polynomial R)) = 0 :=
        PowerSeries.constantCoeff_subst_eq_zero hy0 _ hlog0
      rw [map_mul, hcc, mul_zero]
    have hrootMap : PowerSeries.map (Polynomial.evalRingHom ρ)
        (PowerSeries.C (-Polynomial.X * (((Units.map Polynomial.C.toMonoidHom z)⁻¹ :
            (Polynomial R)ˣ) : Polynomial R)) *
          PowerSeries.subst
            (PowerSeries.C Polynomial.X *
              (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                PowerSeries.X))
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else
                (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))) =
        PowerSeries.C (-ρ * (((z⁻¹ : Rˣ) : R))) *
          PowerSeries.subst
            (PowerSeries.C ρ *
              (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X))
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else
                (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) := by
      have hsub := map_subst_genQ (Polynomial.evalRingHom ρ) (RingHom.id ℚ)
        (fun q => RingHom.map_rat_algebraMap _ q)
        _ hy0 (PowerSeries.mk fun k : ℕ =>
          if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))
      simp only [PowerSeries.map_id, id_eq] at hsub
      rw [map_mul, hsub, hyMap]
      congr 1
      simp only [PowerSeries.map_C, map_neg, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C, hzSinvval, neg_mul]
    have hstir0 : PowerSeries.constantCoeff
        (PowerSeries.C (((Units.map Polynomial.C.toMonoidHom z : (Polynomial R)ˣ) :
            Polynomial R)) *
          (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
            PowerSeries.X) *
          PowerSeries.invOfUnit
            (1 + PowerSeries.C Polynomial.X *
              (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                PowerSeries.X)) 1 :
          PowerSeries (Polynomial R)) = 0 := by
      simp only [map_mul, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
        mul_zero, zero_mul]
    have hstirMap : PowerSeries.map (Polynomial.evalRingHom ρ)
        (PowerSeries.C (((Units.map Polynomial.C.toMonoidHom z : (Polynomial R)ˣ) :
            Polynomial R)) *
          (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
            PowerSeries.X) *
          PowerSeries.invOfUnit
            (1 + PowerSeries.C Polynomial.X *
              (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                PowerSeries.X)) 1) =
        PowerSeries.C (z : R) *
          (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) *
          PowerSeries.invOfUnit
            (1 + PowerSeries.C ρ *
              (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) 1 := by
      rw [map_mul, map_mul, haInvMap]
      congr 1
      · simp [hzSval]
      · have hinv : PowerSeries.map (Polynomial.evalRingHom ρ)
            (PowerSeries.invOfUnit
              (1 + PowerSeries.C Polynomial.X *
                (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                  PowerSeries.X)) 1) *
            (1 + PowerSeries.C ρ *
              (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) = 1 := by
          have h1y : (1 + PowerSeries.C ρ *
                (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) :
                PowerSeries R) = PowerSeries.map (Polynomial.evalRingHom ρ)
              (1 + PowerSeries.C Polynomial.X *
                (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                  PowerSeries.X)) := by
            rw [map_add, map_one, hyMap]
          rw [h1y, ← map_mul]
          have hcc : PowerSeries.constantCoeff
              (1 + PowerSeries.C Polynomial.X *
                (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                  PowerSeries.X) : PowerSeries (Polynomial R)) = ((1 : (Polynomial R)ˣ) :
                Polynomial R) := by
            simp only [map_add, hy0, add_zero, map_one, Units.val_one]
          rw [PowerSeries.invOfUnit_mul _ _ hcc]
          simp
        have hinvR : PowerSeries.invOfUnit
            (1 + PowerSeries.C ρ *
              (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) 1 *
            (1 + PowerSeries.C ρ *
              (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) = 1 := by
          apply PowerSeries.invOfUnit_mul
          have hy0R : PowerSeries.constantCoeff
              (PowerSeries.C ρ *
                (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) :
                PowerSeries R) = 0 := by
            simp [map_mul, PowerSeries.constantCoeff_X]
          simp [hy0R]
        -- cancel the common unit factor `1 + y`
        set Ainv : PowerSeries R := PowerSeries.map (Polynomial.evalRingHom ρ)
          (PowerSeries.invOfUnit
            (1 + PowerSeries.C Polynomial.X *
              (PowerSeries.C (algebraMap ℚ (Polynomial R) ((w⁻¹ : ℚˣ) : ℚ)) *
                PowerSeries.X)) 1) with hAinv
        set Cinv : PowerSeries R := PowerSeries.invOfUnit
          (1 + PowerSeries.C ρ *
            (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) 1 with hCinv
        set Bv : PowerSeries R := 1 + PowerSeries.C ρ *
          (PowerSeries.C (algebraMap ℚ R ((w⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) with hBv
        calc Ainv = Ainv * (Cinv * Bv) := by rw [show Cinv * Bv = 1 from hinvR, mul_one]
          _ = (Ainv * Bv) * Cinv := by ring
          _ = Cinv := by rw [show Ainv * Bv = 1 from hinv, one_mul]
    rw [weightedStationaryNormalFactor_unit_eq, weightedStationaryNormalFactor_unit_eq]
    dsimp only
    rw [map_mul, map_mul]
    congr 1
    · congr 1
      · have hexp := map_subst_gen (Polynomial.evalRingHom ρ) (Polynomial.evalRingHom ρ)
          (fun x => by simp only [Algebra.algebraMap_self, RingHom.id_apply]) _ hroot0
          (PowerSeries.exp (Polynomial R))
        rw [hexp, hrootMap, PowerSeries.map_exp]
      · have hbinom := map_subst_gen (Polynomial.evalRingHom ρ) (Polynomial.evalRingHom ρ)
          (fun x => by simp only [Algebra.algebraMap_self, RingHom.id_apply]) _ hy0
          (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))
        rw [hbinom, hyMap, hmapBinom]
    · have hbern := map_subst_genQ (Polynomial.evalRingHom ρ) (RingHom.id ℚ)
        (fun q => RingHom.map_rat_algebraMap _ q) _ hstir0
        bernoulliStirlingStationaryExpansion
      simp only [PowerSeries.map_id, id_eq] at hbern
      rw [hbern, hstirMap]
  -- Integrand naturality.
  have hInt : PowerSeries.map (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
      (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
        (Units.map Polynomial.C.toMonoidHom z)
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) 0 1) =
      weightedStationaryIntegrand (w : ℚ) 1 ρ z
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) 0 1 := by
    rw [weightedStationaryIntegrand_eq, weightedStationaryIntegrand_eq]
    simp only [map_mul]
    congr 1
    · congr 1
      · have hphase0 : PowerSeries.constantCoeff
            (PowerSeries.C (Polynomial.C (-(((Units.map Polynomial.C.toMonoidHom z)⁻¹ :
                (Polynomial R)ˣ) : Polynomial R))) *
              (PowerSeries.mk fun k =>
                if k = 0 then 0 else
                  Polynomial.monomial (k + 2)
                    (algebraMap ℚ (Polynomial R)
                      (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) :
              PowerSeries (Polynomial (Polynomial R)))) = 0 := by
          rw [map_mul, PowerSeries.constantCoeff_C,
            ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
          simp
        have hexp := map_subst_gen (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
          (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
          (fun x => by simp only [Algebra.algebraMap_self, RingHom.id_apply]) _ hphase0
          (PowerSeries.exp (Polynomial (Polynomial R)))
        set phaseS : PowerSeries (Polynomial (Polynomial R)) :=
          PowerSeries.mk fun k =>
            if k = 0 then 0 else
              Polynomial.monomial (k + 2)
                (algebraMap ℚ (Polynomial R)
                  (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) with hphaseSdef
        set phaseR : PowerSeries (Polynomial R) :=
          PowerSeries.mk fun k =>
            if k = 0 then 0 else
              Polynomial.monomial (k + 2)
                (algebraMap ℚ R
                  (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) with hphaseRdef
        have hphaseMap : PowerSeries.map (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
            phaseS = phaseR := by
          rw [hphaseSdef, hphaseRdef]
          ext n
          simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
          split_ifs with hn
          · simp only [map_zero]
          · simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial,
              RingHom.map_rat_algebraMap]
        have hargA : PowerSeries.map (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
            (PowerSeries.C (Polynomial.C
              (-(((Units.map Polynomial.C.toMonoidHom z)⁻¹ : (Polynomial R)ˣ) :
                Polynomial R))) * phaseS) =
            PowerSeries.C (Polynomial.C (-(((z⁻¹ : Rˣ) : R)))) * phaseR := by
          rw [map_mul, hphaseMap]
          congr 1
          rw [PowerSeries.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, hzSinvval]
          simp only [map_neg, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        rw [hexp, PowerSeries.map_exp, hargA]
      · have hresc := (PowerSeries.rescale_map
          (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
          (Polynomial.C (algebraMap ℚ (Polynomial R) (1 - 1 / 2 - ((0 : ℤ) : ℚ)) -
            Polynomial.X * (((Units.map Polynomial.C.toMonoidHom z)⁻¹ : (Polynomial R)ˣ) :
              Polynomial R)) * Polynomial.X)
          (PowerSeries.exp (Polynomial (Polynomial R)))).symm
        rw [hresc, PowerSeries.map_exp]
        congr 2
        rw [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X]
        congr 1
        rw [map_sub, RingHom.map_rat_algebraMap, hzSinvval, map_mul]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C]
    · have harg0 : PowerSeries.constantCoeff
            (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) *
              PowerSeries.X ^ 2 *
              PowerSeries.rescale (-Polynomial.X)
                (PowerSeries.exp (Polynomial (Polynomial R))) :
              PowerSeries (Polynomial (Polynomial R))) = 0 := by
          rw [map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X]
          simp only [zero_pow (show (2 : ℕ) ≠ 0 by norm_num), mul_zero, zero_mul]
      have hsub := map_subst_gen (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
          (Polynomial.evalRingHom ρ) (fun x => by
            simp [Polynomial.algebraMap_apply]) _ harg0
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
            (Units.map Polynomial.C.toMonoidHom z) * 1)
      have hargMap : PowerSeries.map (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
            (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) *
              PowerSeries.X ^ 2 *
              PowerSeries.rescale (-Polynomial.X)
                (PowerSeries.exp (Polynomial (Polynomial R)))) =
            PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) *
              PowerSeries.X ^ 2 *
              PowerSeries.rescale (-Polynomial.X)
                (PowerSeries.exp (Polynomial R)) := by
          have hresc : PowerSeries.map (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
              (PowerSeries.rescale (-Polynomial.X)
                (PowerSeries.exp (Polynomial (Polynomial R)))) =
              PowerSeries.rescale (-Polynomial.X)
                (PowerSeries.exp (Polynomial R)) := by
            rw [← PowerSeries.rescale_map, PowerSeries.map_exp]
            simp only [map_neg, Polynomial.coe_mapRingHom, Polynomial.map_X]
          rw [map_mul, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, hresc]
          congr 2
          rw [Polynomial.coe_mapRingHom, Polynomial.map_C,
            RingHom.map_rat_algebraMap]
      rw [hsub, hargMap, map_mul, map_one, hNF]
  calc (PowerSeries.coeff k
        (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
          (Units.map Polynomial.C.toMonoidHom z)
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
            (Units.map Polynomial.C.toMonoidHom z)) 0 1)).map
        (Polynomial.evalRingHom ρ) =
      PowerSeries.coeff k (PowerSeries.map
        (Polynomial.mapRingHom (Polynomial.evalRingHom ρ))
        (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
          (Units.map Polynomial.C.toMonoidHom z)
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
            (Units.map Polynomial.C.toMonoidHom z)) 0 1)) := by
        rw [PowerSeries.coeff_map]
        simp only [Polynomial.coe_mapRingHom]
    _ = PowerSeries.coeff k
        (weightedStationaryIntegrand (w : ℚ) 1 ρ z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) 0 1) := by
        rw [hInt]

end HodgeAtoms
