module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.is_unit_matrix_of_leading_det
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Column orders and a nonsingular leading matrix suffice after ramification. -/
theorem ramifiedMatrix_isUnit {K : Type} [Fintype K] [DecidableEq K]
    (M : Matrix K K (LaurentSeries ℂ)) (s : ℤ) (hs : 0 < s)
    (a : K → K → ℤ → ℂ) (e : K → ℤ)
    (hcoeff : ∀ i j k, (M i j).coeff k = if s ∣ k then a i j (k / s) else 0)
    (hmin : ∀ i j k, k < e j → a i j k = 0)
    (hj : IsUnit (Matrix.of fun i j => a i j (e j))) :
    IsUnit M := by
  let J : Matrix K K ℂ := Matrix.of fun i j => a i j (e j)
  let c : ℂ →+* Polynomial ℂ := Polynomial.C
  let φ : LaurentSeries ℂ →+* LaurentSeries (Polynomial ℂ) := HahnSeries.mapRingHom c
  let ψ : LaurentSeries (Polynomial ℂ) →+* LaurentSeries ℂ :=
    HahnSeries.mapRingHom (Polynomial.evalRingHom 0)
  have hu : IsUnit (φ.mapMatrix M) := by
    refine isUnit_matrix_of_leading_det _ (fun j => s * e j) (c.mapMatrix J) J.det
      ((Matrix.isUnit_iff_isUnit_det J).mp hj).ne_zero ?_ ?_ (c.map_det J).symm
    · intro i j k hk
      change (φ (M i j)).coeff k = 0
      unfold φ
      rw [HahnSeries.coeff_mapRingHom]
      rw [hcoeff]
      split
      · rw [hmin i j _ ((Int.ediv_lt_iff_lt_mul hs).mpr (by rw [mul_comm]; exact hk)), map_zero]
      · exact map_zero c
    · intro i j
      change (φ (M i j)).coeff (s * e j) = c (a i j (e j))
      unfold φ
      rw [HahnSeries.coeff_mapRingHom]
      rw [hcoeff, ite_eq_left (dvd_mul_right s _), Int.mul_ediv_cancel_left _ hs.ne']
  have hh : ψ.mapMatrix (φ.mapMatrix M) = M := by
    refine Matrix.ext fun i j => HahnSeries.ext (funext fun k => ?_)
    change (ψ (φ (M i j))).coeff k = (M i j).coeff k
    unfold ψ φ
    rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom]
    change Polynomial.eval 0 (Polynomial.C ((M i j).coeff k)) = _
    rw [Polynomial.eval_C]
  exact hh ▸ hu.map ψ.mapMatrix

end HodgeAtoms
