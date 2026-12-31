module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator

public noncomputable section
namespace HodgeAtoms
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

theorem descendantSeries_scalar_mul {K D A : Type} [LinearOrder K] [AddCommMonoid D]
    [CommRing A] {p : K → ZMod 2} {e : D →+ ℝ}
    (c : A) (x : 𝒮(p,e,LaurentSeries A)) (d : D) (m : K →₀ ℕ) (k : ℤ) :
    let a : 𝒮(p,e,LaurentSeries A) := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id _ _) (HahnSeries.C c))
    let F := fun y : 𝒮(p,e,LaurentSeries A) => ((y.coeff d).coeff m).coeff k
    F (a * x) = c * F x ∧ F (x * a) = c * F x := by
  intro a F
  have h := novikovSuper_smul_eq_mul (HahnSeries.C c : LaurentSeries A) x
  have hs : F ((HahnSeries.C c : LaurentSeries A) • x) = c * F x := by
    dsimp only [F]
    rw [TauCeti.NovikovSeries.coeff_smul, TauCeti.SuperMvPowerSeries.coeff_smul,
      smul_eq_mul, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  exact ⟨(congrArg F h.1.symm).trans hs, (congrArg F h.2.symm).trans hs⟩

end HodgeAtoms
