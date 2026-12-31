module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative

public noncomputable section
open TauCeti
open scoped Classical
namespace HodgeAtoms
set_option quotPrecheck false
local notation "ℙ" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id ℙ ℙ)) _ e

/-- Expand a product with loop-constant right factor at an odd-squarefree
monomial, retaining the finite Novikov and bulk antidiagonals. -/
theorem rpow_product_antidiagonals
    {J L : Type} [LinearOrder J] [AddCommGroup L]
    (p : J → ZMod 2) (D : AddSubmonoid L) (e : D →+ ℝ)
    (x y : 𝒮(p,e))
    (hy : ∀ d m, (y.coeff d).coeff m = PowerSeries.C (PowerSeries.coeff 0 ((y.coeff d).coeff m)))
    (d : D) (m : J →₀ ℕ) (k : ℤ) (n : ℕ) (hm : OddSquarefree p m) :
    (PowerSeries.coeff n (((x * y).coeff d).coeff m)).coeff k =
      ∑ q ∈ (NovikovSeries.finite_setOf_add_eq x y d).toFinset,
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
          (-1 : ℂ) ^ koszulExponent p r.1 r.2 *
            ((PowerSeries.coeff n ((x.coeff q.1).coeff r.1)) *
              (PowerSeries.coeff 0 ((y.coeff q.2).coeff r.2))).coeff k := by
  let A := SuperMvPowerSeries p (AlgHom.id ℙ ℙ)
  let get : A →+ ℙ :=
    { toFun := fun a => a.coeff m
      map_zero' := SuperMvPowerSeries.coeff_zero _
      map_add' := fun _ _ => SuperMvPowerSeries.coeff_add _ _ _ }
  have hσ (t : ℕ) (a : ℙ) : ((AlgHom.id ℙ ℙ) ^ t) a = a := by
    induction t with
    | zero => rw [pow_zero]; rfl
    | succ t ih => rw [pow_succ, AlgHom.mul_apply, AlgHom.id_apply, ih]
  change (PowerSeries.coeff n (get ((x * y).coeff d))).coeff k = _
  rw [NovikovSeries.coeff_mul, map_sum, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (PowerSeries.coeff n ((x.coeff q.1 * y.coeff q.2).coeff m)).coeff k = _
  rw [SuperMvPowerSeries.coeff_mul _ _ hm, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hσ, hy q.2 r.2, Units.smul_def, map_zsmul, PowerSeries.coeff_mul_C,
    HahnSeries.coeff_smul, zsmul_eq_mul]
  simp
end HodgeAtoms
