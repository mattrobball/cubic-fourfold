module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Lift the unit and its inverse together from the polynomial coefficient ring. -/
theorem loopOrigin_of_polynomial_unit
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (Ψ : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let P : Matrix K K (LaurentSeries (Polynomial ℂ)) := Matrix.of fun i j =>
      (((Ψ i j).coeff 0).coeff 0).map LaurentPolynomial.trunc
    let pos (A : Matrix K K R) := ∀ i j d m k (z : ℤ), z < 0 →
      ((((A i j).coeff d).coeff m).coeff k).coeff z = 0
    pos Ψ → IsUnit P → IsUnit (Ψ.map origin) ∧ pos (Ring.inverse (Ψ.map origin)) := by
  intro R origin P pos hΨ hu
  let L := LaurentSeries (LaurentPolynomial ℂ)
  let φ : LaurentSeries (Polynomial ℂ) →+* L := HahnSeries.mapRingHom Polynomial.toLaurent
  let ι : L →+* R :=
    { toFun := fun a => NovikovSeries.single 0 (SuperMvPowerSeries.C p _ a)
      map_one' := by rw [map_one, NovikovSeries.single_zero_one]
      map_zero' := by rw [map_zero, NovikovSeries.single_zero]
      map_add' := fun a b => by rw [map_add, NovikovSeries.single_add]
      map_mul' := fun a b => by rw [map_mul, NovikovSeries.single_mul_single, zero_add] }
  let σ := (ι.comp φ).mapMatrix (m := K)
  have hneg (x : Polynomial ℂ) (z : ℤ) (hz : z < 0) : x.toLaurent.coeff z = 0 := by
    rw [LaurentPolynomial.coeff_toLaurent]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨n, rfl⟩
    exact (not_lt.mpr (Int.natCast_nonneg n)) hz
  have he : Ψ.map origin = σ P := by
    refine Matrix.ext fun i j => congrArg ι (HahnSeries.ext (funext fun k =>
      LaurentPolynomial.ext fun z => ?_))
    unfold φ
    rw [HahnSeries.coeff_mapRingHom]
    change ((((Ψ i j).coeff 0).coeff 0).coeff k).coeff z =
      (LaurentPolynomial.trunc ((((Ψ i j).coeff 0).coeff 0).coeff k)).toLaurent.coeff z
    rcases lt_or_ge z 0 with hz | hz
    · rw [hneg _ _ hz, hΨ i j 0 0 k z hz]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      rw [LaurentPolynomial.coeff_toLaurent_natCast, LaurentPolynomial.coeff_trunc]
  rw [he]
  have hunit := hu.map σ
  refine ⟨hunit, ?_⟩
  have hinv : Ring.inverse (σ P) = σ (Ring.inverse P) := by
    have hm : σ P * σ (Ring.inverse P) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel P hu, map_one]
    exact (by rw [← Ring.inverse_mul_cancel_left (σ P) (σ (Ring.inverse P)) hunit,
      hm, mul_one] : σ (Ring.inverse P) = Ring.inverse (σ P)).symm
  rw [hinv]
  intro i j d m k z hz
  change ((((NovikovSeries.single 0 (SuperMvPowerSeries.C p _ (φ (Ring.inverse P i j))) : R).coeff d).coeff m).coeff k).coeff z = 0
  by_cases hd : d = 0
  · subst d
    rw [NovikovSeries.coeff_single_same]
    by_cases hm : m = 0
    · subst m
      rw [SuperMvPowerSeries.coeff_zero_C]
      unfold φ
      rw [HahnSeries.coeff_mapRingHom]
      exact hneg _ _ hz
    · rw [SuperMvPowerSeries.coeff_C_of_ne_zero hm]
      rfl
  · rw [NovikovSeries.coeff_single_of_ne hd]
    rfl

end HodgeAtoms
