module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

open Polynomial
open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

/-- A family of translated Euler coefficient maps on a polynomial subring moves to an equal
polynomial subring, together with the polynomials over an equal finite homogeneous subring. -/
theorem IsTranslatedEulerCoefficientMap.exists_on_equal_subrings
    {M MY U J σ κ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    {ω : M →+ ℝ} {ωY : MY →+ ℝ}
    {P P' F F' : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω)}
    (hP : P' = P) (hF : F' = F) (hle : F ≤ P) (hle' : F' ≤ P')
    {push : M →+ MY} {ex : M →+ ℤ} {pairing : J → M →+ ℂ}
    {bulk : κ → U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    {divisor : κ → J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    {c : κ → J → ℂ}
    {ψ : κ → P →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    (h : ∀ j, IsTranslatedEulerCoefficientMap ω ωY P push ex pairing (bulk j) (divisor j) (c j)
      (ψ j)) :
    ∃ ψ' : κ → P' →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY),
      (∀ j, IsTranslatedEulerCoefficientMap ω ωY P' push ex pairing (bulk j) (divisor j) (c j)
        (ψ' j)) ∧
      ∀ f : F'[X], ∃ g : F[X], g.map F.subtype = f.map F'.subtype ∧
        ∀ j, g.map ((ψ j).comp (Subring.inclusion hle)) =
          f.map ((ψ' j).comp (Subring.inclusion hle')) := by
  subst hP
  subst hF
  exact ⟨ψ, h, fun f => ⟨f, rfl, fun _ => rfl⟩⟩

end HodgeAtoms
