module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative

public noncomputable section

open TauCeti
open Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "ℙ" => PowerSeries (LaurentSeries ℂ)

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Lift coefficientwise commutation of a complex matrix with a power series matrix
to commutation of the corresponding origin matrices in the completed ring. -/
theorem rpow_origin_comm_of_coeff
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (M : Matrix K K 𝒮(p,e,ℙ)) (c : K → K → ℂ) :
    let B (i j : K) := ((M i j).coeff 0).coeff 0
    let C (a : ℂ) : ℙ := PowerSeries.C (HahnSeries.C a)
    let embed (a : ℙ) : 𝒮(p,e,ℙ) :=
      NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ) a)
    let origin (x : 𝒮(p,e,ℙ)) := embed ((x.coeff 0).coeff 0)
    let cup := Matrix.of fun i j => embed (C (c i j))
    (∀ i j n k, (∑ t, c t j * (PowerSeries.coeff n (B i t)).coeff k) =
      ∑ t, (PowerSeries.coeff n (B t j)).coeff k * c i t) →
    cup * M.map origin = M.map origin * cup := by
  intro B C embed origin cup h
  let f : ℙ →+* 𝒮(p,e,ℙ) :=
    { toFun := embed
      map_zero' := by simp only [embed, map_zero, NovikovSeries.single_zero]
      map_one' := by simp only [embed, map_one, NovikovSeries.single_zero_one]
      map_add' := by intros; simp only [embed, map_add, NovikovSeries.single_add]
      map_mul' := by
        intros
        simp only [embed, map_mul, NovikovSeries.single_mul_single, zero_add] }
  let A := Matrix.of fun i j => C (c i j)
  let T := Matrix.of B
  have hAT : A * T = T * A := by
    refine Matrix.ext fun i j => PowerSeries.ext fun n => HahnSeries.ext <| funext fun k => ?_
    have hm (a : ℂ) (b : ℙ) :
        (PowerSeries.coeff n (C a * b)).coeff k = a * (PowerSeries.coeff n b).coeff k := by
      dsimp only [C]
      rw [PowerSeries.coeff_C_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
      rfl
    have hm' (a : ℂ) (b : ℙ) :
        (PowerSeries.coeff n (b * C a)).coeff k = a * (PowerSeries.coeff n b).coeff k := by
      rw [mul_comm, hm]
    simp only [Matrix.mul_apply, A, T, Matrix.of_apply, map_sum, HahnSeries.coeff_sum, hm, hm']
    rw [h i j n k]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  change A.map f * T.map f = T.map f * A.map f
  rw [← Matrix.map_mul, ← Matrix.map_mul, hAT]

end HodgeAtoms
