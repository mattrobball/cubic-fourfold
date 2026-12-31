module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Data.Finset.NatAntidiagonal
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ordered_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section

open TauCeti
open scoped Classical BigOperators

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- If a matrix over the power-series loop ring has identity loop-zero slice, then dividing it
by its origin value also has identity loop-zero slice, and at every nonzero curve or bulk index
the loop-minus-one coefficients of the matrix and of the ratio coincide. -/
theorem powerSeries_origin_inverse_loop_one
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d, d ≠ 0 → 0 < e d)
    (M : Matrix K K (𝒮(p, e, PowerSeries (LaurentSeries ℂ))))
    (hUnit : IsUnit (M.map (fun a : 𝒮(p, e, PowerSeries (LaurentSeries ℂ)) =>
      (TauCeti.NovikovSeries.single (0 : D)
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ)))
          ((a.coeff 0).coeff 0)) :
        𝒮(p, e, PowerSeries (LaurentSeries ℂ))))))
    (hM0 : ∀ i j (d : D) (m : K →₀ ℕ) (k : ℤ),
      (PowerSeries.coeff 0 (((M i j).coeff d).coeff m)).coeff k =
        if d = 0 ∧ m = 0 ∧ k = 0 then (if i = j then (1 : ℂ) else 0) else 0) :
    let U := Ring.inverse (M.map (fun a : 𝒮(p, e, PowerSeries (LaurentSeries ℂ)) =>
      (TauCeti.NovikovSeries.single (0 : D)
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ)))
          ((a.coeff 0).coeff 0)) :
        𝒮(p, e, PowerSeries (LaurentSeries ℂ))))) * M
    (∀ i j (d : D) (m : K →₀ ℕ) (k : ℤ),
      (PowerSeries.coeff 0 (((U i j).coeff d).coeff m)).coeff k =
        if d = 0 ∧ m = 0 ∧ k = 0 then (if i = j then (1 : ℂ) else 0) else 0) ∧
    (∀ i j (d : D) (m : K →₀ ℕ) (k : ℤ), (d ≠ 0 ∨ m ≠ 0) →
      (PowerSeries.coeff 1 (((M i j).coeff d).coeff m)).coeff k =
        (PowerSeries.coeff 1 (((U i j).coeff d).coeff m)).coeff k) := by
  classical
  let A := PowerSeries (LaurentSeries ℂ)
  let R := 𝒮(p, e, A)
  let origin (a : R) : R := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))
  let B : Matrix K K R := M.map origin
  let U : Matrix K K R := Ring.inverse B * M
  have hhom := origin_ringHom_matrix (A := A) p e hp
  have hBfix : B.map origin = B := Matrix.ext fun i j => hhom.1 (M i j)
  have hBU : B * U = M := by
    calc B * U = B * (Ring.inverse B * M) := rfl
      _ = (B * Ring.inverse B) * M := by rw [mul_assoc]
      _ = M := by rw [Ring.mul_inverse_cancel B hUnit, one_mul]
  have hprod (i j : K) (d : D) (m : K →₀ ℕ) :
      (((B * U) i j).coeff d).coeff m =
        ∑ l : K, ((B i l).coeff 0).coeff 0 * ((U l j).coeff d).coeff m :=
    (const_matrix_mul_coeff p e B U hBfix i j d m).1
  have hentry (i j : K) : M i j = (B * U) i j :=
    congrFun (congrFun hBU.symm i) j
  have hcoeff_sum (n : ℕ) (s : Finset K) (g : K → A) (k : ℤ) :
      (PowerSeries.coeff n (∑ x ∈ s, g x)).coeff k =
        ∑ x ∈ s, (PowerSeries.coeff n (g x)).coeff k := by
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, map_add, HahnSeries.coeff_add, ih]
  have hB00 (i l : K) (k : ℤ) :
      (PowerSeries.coeff 0 (((B i l).coeff 0).coeff 0)).coeff k =
        if i = l then (if k = 0 then (1 : ℂ) else 0) else 0 := by
    have hBentry : B i l = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) (((M i l).coeff 0).coeff 0)) := rfl
    rw [hBentry, TauCeti.NovikovSeries.coeff_single_same,
      TauCeti.SuperMvPowerSeries.coeff_C]
    have hM := hM0 i l 0 0 k
    by_cases hi : i = l <;> by_cases hk : k = 0 <;> simpa [hi, hk] using hM
  have hconst_mul (i l : K) (u : LaurentSeries ℂ) (k : ℤ) :
      ((PowerSeries.coeff 0 (((B i l).coeff 0).coeff 0)) * u).coeff k =
        (if i = l then (1 : ℂ) else 0) * u.coeff k := by
    have hbs : PowerSeries.coeff 0 (((B i l).coeff 0).coeff 0) =
        HahnSeries.single (0 : ℤ) (if i = l then (1 : ℂ) else 0) := by
      apply HahnSeries.ext; funext q
      rw [hB00 i l q, HahnSeries.coeff_single]
      by_cases hi : i = l <;> by_cases hq : q = 0 <;> simp [hi, hq]
    rw [hbs, HahnSeries.coeff_single_zero_mul]
  have hU0 (i j : K) (d : D) (m : K →₀ ℕ) (k : ℤ) :
      (PowerSeries.coeff 0 (((U i j).coeff d).coeff m)).coeff k =
        if d = 0 ∧ m = 0 ∧ k = 0 then (if i = j then (1 : ℂ) else 0) else 0 := by
    have hM := hM0 i j d m k
    rw [hentry i j] at hM
    have hsum : (PowerSeries.coeff 0 ((((B * U) i j).coeff d).coeff m)).coeff k =
        ∑ l : K, (if i = l then (1 : ℂ) else 0) *
          (PowerSeries.coeff 0 (((U l j).coeff d).coeff m)).coeff k := by
      rw [hprod i j d m, hcoeff_sum 0]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hps : (PowerSeries.coeff 0 ((((B i l).coeff 0).coeff 0) *
          (((U l j).coeff d).coeff m))) =
          (PowerSeries.coeff 0 (((B i l).coeff 0).coeff 0)) *
            (PowerSeries.coeff 0 (((U l j).coeff d).coeff m)) := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
        simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [hps]
      exact hconst_mul i l _ k
    rw [hsum] at hM
    have hcollapse : ∑ l : K, (if i = l then (1 : ℂ) else 0) *
        (PowerSeries.coeff 0 (((U l j).coeff d).coeff m)).coeff k =
        (PowerSeries.coeff 0 (((U i j).coeff d).coeff m)).coeff k := by
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl, one_mul]
      · intro l _ hli
        have hne : ¬ i = l := fun h => hli h.symm
        rw [if_neg hne, zero_mul]
      · intro hi; simp at hi
    rw [hcollapse] at hM
    exact hM
  refine ⟨hU0, ?_⟩
  intro i j d m k hdm
  rw [hentry i j]
  rw [hprod i j d m, hcoeff_sum 1]
  have hterm (l : K) :
      (PowerSeries.coeff 1 ((((B i l).coeff 0).coeff 0) *
          (((U l j).coeff d).coeff m))).coeff k =
        (if i = l then (1 : ℂ) else 0) *
          (PowerSeries.coeff 1 (((U l j).coeff d).coeff m)).coeff k := by
    have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    have hps : PowerSeries.coeff 1 ((((B i l).coeff 0).coeff 0) *
        (((U l j).coeff d).coeff m)) =
        (PowerSeries.coeff 0 (((B i l).coeff 0).coeff 0)) *
          (PowerSeries.coeff 1 (((U l j).coeff d).coeff m)) +
        (PowerSeries.coeff 1 (((B i l).coeff 0).coeff 0)) *
          (PowerSeries.coeff 0 (((U l j).coeff d).coeff m)) := by
      rw [PowerSeries.coeff_mul, hanti]
      simp
    have hu0 : PowerSeries.coeff 0 (((U l j).coeff d).coeff m) = 0 := by
      apply HahnSeries.ext; funext q
      rw [hU0 l j d m q]
      have hnot : ¬ (d = 0 ∧ m = 0 ∧ q = 0) := by
        intro h
        rcases h with ⟨hd, hm, _⟩
        rcases hdm with hd' | hm'
        · exact hd' hd
        · exact hm' hm
      simp [hnot]
    rw [hps, HahnSeries.coeff_add, hu0, mul_zero, HahnSeries.coeff_zero, add_zero]
    exact hconst_mul i l (PowerSeries.coeff 1 (((U l j).coeff d).coeff m)) k
  refine (Finset.sum_congr rfl fun l _ => hterm l).trans ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, one_mul]
  · intro l _ hli
    have hne : ¬ i = l := fun h => hli h.symm
    rw [if_neg hne, zero_mul]
  · intro hi; simp at hi

end HodgeAtoms
