module

public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Complex.Basic

public noncomputable section
open TauCeti
namespace HodgeAtoms

local notation "Series(" p "," e ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) _ e

/-- A fixed vector at each Laurent exponent yields a fixed series after
ramification and constant inclusion in the bulk and Novikov variables. -/
theorem fixed_ramified_coordinates
    {K D V : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    [AddCommGroup V] [Module ℂ V]
    (p : K → ZMod 2) (e : D →+ ℝ) (b : K → V) (hb : LinearIndependent ℂ b)
    (L : V →ₗ[ℂ] V) (U : Matrix K K ℂ)
    (hU : ∀ i, L (b i) = ∑ j, U j i • b j)
    (x : K → LaurentSeries ℂ) (s : ℤ) (y : K → LaurentSeries ℂ)
    (hx : ∀ i k, (x i).coeff k = if s ∣ k then (y i).coeff (k / s) else 0)
    (hy : ∀ k, L (∑ i, (y i).coeff k • b i) = ∑ i, (y i).coeff k • b i) :
    let scalar (a : LaurentSeries ℂ) : Series(p,e) := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ a)
    (fun i => ∑ j, scalar (HahnSeries.C (U i j)) * scalar (x j)) = fun i => scalar (x i) := by
  intro scalar
  have hm (k : ℤ) : (fun i => ∑ j, U i j * (y j).coeff k) = fun i => (y i).coeff k := by
    apply hb.fintypeLinearCombination_injective
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, ← hy k, map_sum]
    simp only [Finset.sum_smul, map_smul, hU, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have hs (i : K) : ∑ j, HahnSeries.C (U i j) * x j = x i := by
    apply HahnSeries.ext
    funext k
    simp only [HahnSeries.coeff_sum, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, hx]
    by_cases hk : s ∣ k
    · simp only [ite_eq_left hk]
      exact congrFun (hm (k / s)) i
    · simp only [ite_eq_right hk, mul_zero, Finset.sum_const_zero]
  let lift : LaurentSeries ℂ →+* Series(p,e) :=
    { toFun := scalar
      map_zero' := by simp only [scalar, map_zero, NovikovSeries.single_zero]
      map_one' := by simp only [scalar, map_one]; rfl
      map_add' := fun a b => by simp only [scalar, map_add, NovikovSeries.single_add]
      map_mul' := fun a b => by
        simp only [scalar, map_mul, NovikovSeries.single_mul_single, zero_add] }
  funext i
  have hi := congrArg lift (hs i)
  rw [map_sum] at hi
  simp only [map_mul] at hi
  exact hi

end HodgeAtoms
