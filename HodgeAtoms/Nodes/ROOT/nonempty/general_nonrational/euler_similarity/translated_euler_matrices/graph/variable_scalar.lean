module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing

public section

open scoped MvPowerSeries.WithPiTopology Classical

namespace HodgeAtoms

variable {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
  (ω : M →+ ℝ) (ωY : MY →+ ℝ)

local notation "B" => TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY
local notation "S" => MvPowerSeries σ B

/-- A translated Euler coefficient map sends a bulk variable at Novikov degree zero to its
prescribed image `bulk u`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.variable_scalar"]
theorem translatedEulerCoefficientMap_variable
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω))
    (push : M →+ MY) (exponent : M →+ ℤ) (pairing : J → M →+ ℂ)
    (bulk : U → S) (divisor : J → S) (constant : J → ℂ)
    (ψ : R →+* S)
    (h : IsTranslatedEulerCoefficientMap ω ωY R push exponent pairing bulk divisor constant ψ)
    (f : R) (u : U)
    (hf : f.val = TauCeti.NovikovSeries.single 0 (MvPowerSeries.X u)) :
    ψ f = bulk u := by
  classical
  have hp : ∀ δ : M,
      (((fun δ => if δ = 0 then MvPolynomial.X u else 0) δ : MvPolynomial U ℂ) :
        MvPowerSeries U ℂ) = f.val.coeff δ := by
    intro δ
    by_cases hδ : δ = 0
    · subst hδ
      simp [hf]
    · simp [hδ, hf]
  apply MvPowerSeries.ext
  intro I
  apply TauCeti.NovikovSeries.ext
  intro β
  obtain ⟨-, hcoeff⟩ := h.coefficients f
    (fun δ => if δ = 0 then MvPolynomial.X u else 0) hp I β
  dsimp only at hcoeff
  rw [hcoeff, finsum_eq_single _ (0 : M)]
  · simp [HahnSeries.single_zero_one]
    have h1 : ∀ x : S, (1 : S) * x = x := fun x => one_mul x
    have hmul1 : ∀ x : S, x * (1 : S) = x := fun x => mul_one x
    have hmul0 : ∀ x : S, x * (0 : S) = 0 := fun x => mul_zero x
    have hsum : (∑ x : J, divisor x * (0 : S) - 0) = 0 := by
      simp only [hmul0, sub_self, Finset.sum_const_zero]
    have hE : NormedSpace.exp (∑ x : J, divisor x * (0 : S) - 0) = (1 : S) := by
      rw [hsum]
      exact NormedSpace.exp_zero
    have hS : (1 * bulk u * (1 * NormedSpace.exp (∑ x : J, divisor x * (0 : S) - 0)) : S) =
        bulk u := by
      simp only [hE, h1, hmul1]
    exact congrArg (fun s : S => ((MvPowerSeries.coeff I s).coeff β)) hS
  · intro δ hδ
    simp [hδ]

end HodgeAtoms
