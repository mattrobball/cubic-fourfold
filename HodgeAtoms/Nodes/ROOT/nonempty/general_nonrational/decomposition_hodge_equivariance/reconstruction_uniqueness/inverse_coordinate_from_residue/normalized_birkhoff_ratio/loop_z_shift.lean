module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

namespace HodgeAtoms

open TauCeti
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- The loop ring admits an element whose left multiplication shifts all loop coefficients. -/
@[blueprint "HodgeAtoms.exists_loopZShift"]
theorem exists_loopZShift {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) :
    ∃ Z : 𝒮(p,e,A∞), ∀ (x : 𝒮(p,e,A∞)) (z : ℤ),
      loopCoeffHom p e z (Z * x) = loopCoeffHom p e (z + 1) x := by
  classical
  let Z : 𝒮(p,e,A∞) :=
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.T (-1))))
  refine ⟨Z, fun x z => ?_⟩
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  apply HahnSeries.ext
  funext k
  rw [loopCoeffHom_coeff, loopCoeffHom_coeff]
  dsimp only [Z]
  have hs : ∀ q ∈ ({((0 : D), d)} : Finset (D × D)), q.1 + q.2 = d := by
    intro q hq
    rw [Finset.mem_singleton] at hq
    rw [hq]
    exact zero_add d
  have hab : ∀ u v : D, u + v = d →
      ((TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _
          (HahnSeries.C (LaurentPolynomial.T (-1)))) : 𝒮(p,e,A∞)).coeff u ≠ 0) →
      x.coeff v ≠ 0 → (u, v) ∈ ({((0 : D), d)} : Finset (D × D)) := by
    intro u v huv hu _
    rw [Finset.mem_singleton]
    by_cases hu0 : u = 0
    · subst hu0; rw [zero_add] at huv; rw [huv]
    · exact (hu (by rw [TauCeti.NovikovSeries.coeff_single_of_ne hu0])).elim
  rw [TauCeti.NovikovSeries.coeff_mul_eq_sum (s := {((0 : D), d)})
      (fun q hq => hs q hq) hab,
    Finset.sum_singleton]
  rw [TauCeti.NovikovSeries.coeff_single_same,
    TauCeti.SuperMvPowerSeries.coeff_C_mul]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T]
  congr 1

end HodgeAtoms
