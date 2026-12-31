module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.novikov_coeff_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.constant_vector

public noncomputable section

open TauCeti
namespace HodgeAtoms

local notation "𝒮(" p "," e ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ e

/-- Reflect the loop exponent to apply the regular inverse theorem to a matrix with
identity origin supported in nonpositive loop powers. -/
theorem loopNonpos_inverse_of_origin_one
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (A : Matrix K K 𝒮(p,e)) (hA : IsUnit A) :
    let origin (x : 𝒮(p,e)) : 𝒮(p,e) := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((x.coeff 0).coeff 0))
    A.map origin = 1 →
    (∀ i j d m k (z : ℤ), 0 < z → ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) →
    ∀ i j d m k (z : ℤ), 0 < z →
      ((((Ring.inverse A i j).coeff d).coeff m).coeff k).coeff z = 0 := by
  intro origin h0 hn
  let L := LaurentSeries (LaurentPolynomial ℂ)
  let inv : LaurentPolynomial ℂ →+* LaurentPolynomial ℂ := LaurentPolynomial.invert.toRingEquiv.toRingHom
  let ι : L →+* L := HahnSeries.mapRingHom inv
  obtain ⟨φ, hc, -⟩ := novikovSuper_coeff_map p e ι
  have hz (x : 𝒮(p,e)) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      ((((φ x).coeff d).coeff m).coeff k).coeff z =
        (((x.coeff d).coeff m).coeff k).coeff (-z) := by
    rw [hc]
    dsimp only [ι]
    rw [HahnSeries.coeff_mapRingHom]
    exact LaurentPolynomial.invert_apply (((x.coeff d).coeff m).coeff k) z
  have hor (x : 𝒮(p,e)) : origin (φ x) = φ (origin x) := by
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [hc]
    dsimp only [origin]
    by_cases hd : d = 0
    · subst d
      rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
        SuperMvPowerSeries.coeff_C, SuperMvPowerSeries.coeff_C, hc]
      split_ifs <;> simp
    · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd,
        SuperMvPowerSeries.coeff_zero, map_zero]
  have h0' : (A.map φ).map origin = 1 := by
    calc
      _ = (A.map origin).map φ := Matrix.ext fun i j => hor (A i j)
      _ = 1 := by rw [h0, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hu := originMatrix_map_unit p e φ (map_zero φ) (map_add φ) (map_mul φ) (map_one φ) A hA
  have hreg := loopNonneg_inverse p e hp hfin (A.map φ) hu (by
    intro i j d m k z h
    rw [Matrix.map_apply, hz]
    exact hn i j d m k (-z) (neg_pos.mpr h))
  dsimp only at hreg
  change (A.map φ).map origin = 1 at h0'
  rw [h0', Ring.inverse_one] at hreg
  have hone : ∀ i j d m k (z : ℤ), z < 0 →
      (((((1 : Matrix K K 𝒮(p,e)) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z h
    rw [Matrix.one_apply]
    split_ifs
    · have hc1 := loopConstant_coeff p e 1 d m k z
      rw [map_one, map_one, map_one, NovikovSeries.single_zero_one] at hc1
      exact hc1.trans (ite_eq_right fun he => h.ne he.2.2.2)
    · rw [NovikovSeries.coeff_zero]
      rfl
  intro i j d m k z h
  have hh := hreg isUnit_one hone i j d m k (-z) (neg_neg_of_pos h)
  rw [← originMatrix_map_inverse p e φ (map_zero φ) (map_add φ) (map_mul φ)
    (map_one φ) A hA, Matrix.map_apply, hz, neg_neg] at hh
  exact hh

end HodgeAtoms
