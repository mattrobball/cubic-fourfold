module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.connection_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_support_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.power_series_to_neg_loop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_unit

public noncomputable section
namespace HodgeAtoms
open TauCeti

set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "𝒜" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Expand a normalized solution of the bulk and logarithmic equations in nonpositive
loop degrees, with the same support restriction on its inverse. -/
theorem qde_loop_support
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    [decK : DecidableEq K] (p : K → ZMod 2) (e : D →+ ℝ)
    (he : ∀ d, d ≠ 0 → 0 < e d) (hf : ∀ t : ℝ, {d | e d < t}.Finite)
    (T : Matrix K K ℂ) (hnil : ∃ s : ℕ, T ^ s = 0)
    (χ : D → ℂ) (hχ0 : χ 0 = 0) (hχ : ∀ d, d ≠ 0 → χ d ≠ 0)
    (Q pot : Matrix K K 𝒮(p,e,𝒜)) :
    let W := 𝒮(p,e,𝒜)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let constW (a : 𝒜) : W := NovikovSeries.single 0 (SuperMvPowerSeries.C p _ a)
    let zinv := constW PowerSeries.X
    let cup := Matrix.of fun i j => constW (PowerSeries.C (HahnSeries.C (T i j)))
    let pd (l : K) (a : W) : W :=
      ⟨fun d => SuperMvPowerSeries.pderiv p (AlgHom.id 𝒜 𝒜) l (a.coeff d),
        fun t => (a.finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩
    let logD (a : W) : W :=
      ⟨fun d => SuperMvPowerSeries.C p (AlgHom.id 𝒜 𝒜)
        (PowerSeries.C (HahnSeries.C (χ d))) * a.coeff d,
        fun t => (a.finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz, mul_zero]), hd.2⟩⟩
    let solves (δ : W → W) (B : Matrix K K W) :=
      Q.map δ + (B * Q).map (fun a => zinv * a) =
        (Q * (B + pot.map δ)).map (fun a => zinv * a)
    let c (a : W) d m n := PowerSeries.coeff n ((a.coeff d).coeff m)
    let origin (a : R) : R := NovikovSeries.single 0 (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let neg (A : Matrix K K R) := ∀ i j d m k (z : ℤ), 0 < z → coef (A i j) d m k z = 0
    Q.map (fun a => constW ((a.coeff 0).coeff 0)) = 1 →
    (∀ i j d m n, 0 < n → c (pot i j) d m n = 0) →
    solves logD cup → (∀ l, solves (pd l) 0) →
    ∃ U : Matrix K K R, (∀ i j d m k (z : ℤ), coef (U i j) d m k z =
      if z ≤ 0 then (c (Q i j) d m (-z).toNat).coeff k else 0) ∧
      IsUnit U ∧ neg U ∧ neg (Ring.inverse U) ∧
      (∀ i j d m k, coef (U i j) d m k 0 = coef ((1 : Matrix K K R) i j) d m k 0) ∧
      U.map origin = 1 := by
  obtain rfl : decK = fun a b => LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  intro W R constW zinv cup pd logD solves c origin coef neg hQ hp hlog hbulk
  have h0 (i j : K) (n : ℕ) : c (Q i j) 0 0 n = c ((1 : Matrix K K W) i j) 0 0 n := by
    rw [← hQ, Matrix.map_apply]
    dsimp only [c, constW]
    rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C]
  have shift (a : W) d m n : c (zinv * a) d m 0 = 0 ∧
      c (zinv * a) d m (n + 1) = c a d m n := by
    dsimp only [c, zinv, constW]
    rw [NovikovSeries.coeff_single_zero_mul, SuperMvPowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul]
    exact ⟨rfl, rfl⟩
  have scale (a : W) d m n : c (logD a) d m n = χ d • c a d m n := by
    dsimp only [c, logD]
    rw [SuperMvPowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      HahnSeries.C_mul_eq_smul]
  have eqn (i j : K) : logD (Q i j) = zinv *
      (((Q * cup - cup * Q) i j) + (Q * pot.map logD) i j) := by
    have h := congrFun (congrFun hlog i) j
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      mul_add Q, Matrix.add_apply] at h
    rw [eq_sub_of_add_eq h, ← mul_sub, add_sub_right_comm, Matrix.sub_apply]
  have hsup := connectionSolution_support p e he
    (fun t => (hf (t + 1)).subset fun _ hd => lt_of_le_of_lt hd (lt_add_one t))
    T hnil χ hχ0 hχ Q pot (pot.map logD) h0 hp
    (fun i j => scale (pot i j)) (by
      intro i j d m
      change χ d • c (Q i j) d m 0 = 0
      rw [← scale, eqn]
      exact (shift _ _ _ 0).1) (by
      intro i j d m n
      change χ d • c (Q i j) d m (n + 1) = _
      rw [← scale, eqn, (shift _ _ _ n).2]
      dsimp only [c]
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, map_add]) (by
      intro l i j m n
      have h := congrFun (congrFun (hbulk l) i) j
      rw [Matrix.add_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
        zero_mul, Matrix.zero_apply, mul_zero, add_zero, zero_add] at h
      change c (pd l (Q i j)) 0 m 0 = 0 ∧ c (pd l (Q i j)) 0 m (n + 1) = _
      rw [h]
      exact shift _ _ _ n)
  obtain ⟨U, hu⟩ := exists_neg_loop_expansion p e Q hsup.1
  have h1 (i j : K) d m k (z : ℤ) : coef ((1 : Matrix K K R) i j) d m k z =
      if z ≤ 0 then (c ((1 : Matrix K K W) i j) d m (-z).toNat).coeff k else 0 := by
    classical
    dsimp only [coef, c]
    by_cases hij : i = j
    · rw [Matrix.one_apply, Matrix.one_apply, ite_eq_left hij, ite_eq_left hij,
        NovikovSeries.coeff_one, NovikovSeries.coeff_one]
      by_cases hd : d = 0
      · simp only [ite_eq_left hd, SuperMvPowerSeries.coeff_one]
        by_cases hm : m = 0
        · simp only [ite_eq_left hm, PowerSeries.coeff_one, HahnSeries.coeff_one]
          by_cases hk : k = 0
          · rcases lt_trichotomy z 0 with hz | hz | hz
            · simp [hk, hz.le, hz.ne, show (-z).toNat ≠ 0 by omega, LaurentPolynomial.coeff_one]
            · simp [hk, hz, LaurentPolynomial.coeff_one]
            · simp [hk, hz.ne', not_le.mpr hz, LaurentPolynomial.coeff_one]
          · simp only [ite_eq_right hk]
            split_ifs <;> simp [hk]
        · simp [hm]
      · simp [hd]
    · simp [Matrix.one_apply, hij]
  have hneg : neg U := by
    intro i j d m k z hz
    exact (hu i j d m k z).trans (ite_eq_right (not_le.mpr hz))
  have ho : U.map origin = 1 := by
    have heq (i j : K) : ((U i j).coeff 0).coeff 0 =
        (((1 : Matrix K K R) i j).coeff 0).coeff 0 := by
      apply HahnSeries.ext
      funext k
      apply LaurentPolynomial.ext
      intro z
      change coef (U i j) 0 0 k z = coef _ 0 0 k z
      refine (hu i j 0 0 k z).trans (Eq.trans ?_ (h1 i j 0 0 k z).symm)
      split
      · exact congrArg (fun a : LaurentSeries ℂ => a.coeff k) (h0 i j _)
      · rfl
    have hm : U.map origin = (1 : Matrix K K R).map origin := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, origin, heq]
    have hone : ((((1 : R).coeff 0).coeff 0 : LaurentSeries (LaurentPolynomial ℂ))) = 1 := by
      classical
      rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one, ite_eq_left rfl]
    exact hm.trans (Matrix.map_one origin (by simp [origin]) (by
      dsimp only [origin]
      rw [hone, map_one, NovikovSeries.single_zero_one]))
  have hunit : IsUnit U := originUnitMatrix_isUnit p e he hf U ho
  refine ⟨U, hu, hunit, hneg, ?_, ?_, ho⟩
  · intro i j d m k z hz
    refine loopSupport_inverse p e (fun z => z ≤ 0) (fun _ _ => add_nonpos) he hf U hunit
      (fun i j d m k z hz => hneg i j d m k z (lt_of_not_ge hz)) ?_ ?_ i j d m k z (not_le.mpr hz)
    · change IsUnit (U.map origin)
      rw [ho]
      exact isUnit_one
    · change ∀ i j d m k z, ¬ z ≤ 0 → coef (Ring.inverse (U.map origin) i j) d m k z = 0
      rw [ho, Ring.inverse_one]
      intro i j d m k z hz
      rw [h1, ite_eq_right hz]
  · intro i j d m k
    refine (hu i j d m k 0).trans (Eq.trans ?_ (h1 i j d m k 0).symm)
    rw [ite_eq_left le_rfl, ite_eq_left le_rfl]
    exact congrArg (fun a : LaurentSeries ℂ => a.coeff k) (hsup.2 i j d m)

end HodgeAtoms
