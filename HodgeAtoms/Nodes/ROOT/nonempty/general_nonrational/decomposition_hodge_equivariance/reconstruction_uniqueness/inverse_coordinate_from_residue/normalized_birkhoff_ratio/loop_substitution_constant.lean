module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- A loop bulk substitution fixes a constant complex scalar series: if `x = loopConstR p e c`
and `IsLoopBulkSubstitution p e F x b`, then `b = x`. -/
theorem loopBulkSubstitution_fix_C
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (F : K → 𝒮(p,e,LaurentSeries ℂ))
    (hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (x b : 𝒮(p,e,A∞)) (c : ℂ)
    (hx : IsLoopBulkSubstitution p e F x b)
    (hxc : x = loopConstR p e c) :
    b = x := by
  classical
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  apply HahnSeries.ext
  funext k
  apply LaurentPolynomial.ext
  intro z
  have hconst : ∀ (d : D) (m : K →₀ ℕ) (k : ℤ), (d ≠ 0 ∨ m ≠ 0) →
      (((x.coeff d).coeff m).coeff k).coeff z = 0 := by
    intro d m k hdm
    rw [← loopCoeffHom_coeff p e z x d m k, hxc, loopCoeffHom_const]
    by_cases hz : z = 0
    · rw [ite_eq_left hz, loopConstS_apply]
      rcases hdm with hd | hm
      · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,
          TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
      · by_cases hd : d = 0
        · subst hd
          rw [TauCeti.NovikovSeries.coeff_single_same,
            TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm, HahnSeries.coeff_zero]
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,
            TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
    · rw [ite_eq_right hz, TauCeti.NovikovSeries.coeff_zero,
        TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
  exact loopBulkSubstitution_const_slice_eq p e hpos hfin F hF0 x b hx z hconst d m k

end HodgeAtoms
