module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.constant_scalar

public section

open scoped MvPowerSeries.WithPiTopology Classical

namespace HodgeAtoms

variable {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
  (ω : M →+ ℝ) (ωY : MY →+ ℝ)

local notation "B" => TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY
local notation "S" => MvPowerSeries σ B

/-- A translated Euler coefficient map sends the embedded complex scalar to its target
complex scalar embedding. -/
theorem translatedEulerCoefficientMap_algebraMap
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω))
    (push : M →+ MY) (exponent : M →+ ℤ) (pairing : J → M →+ ℂ)
    (bulk : U → S) (divisor : J → S) (constant : J → ℂ)
    (ψ : R →+* S)
    (h : IsTranslatedEulerCoefficientMap ω ωY R push exponent pairing bulk divisor constant ψ)
    (c : ℂ)
    (hc : algebraMap ℂ (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω) c ∈ R) :
    ∃ f : R, f.val = algebraMap ℂ (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω) c ∧
      ψ f = (@algebraMap ℂ S inferInstance (inferInstanceAs (Semiring S))
        (inferInstanceAs (Algebra ℂ S))) c := by
  refine ⟨⟨algebraMap ℂ (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω) c, hc⟩, rfl, ?_⟩
  have hf : (⟨algebraMap ℂ (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω) c, hc⟩ : R).val =
      TauCeti.NovikovSeries.single 0 (MvPowerSeries.C c) := by
    change algebraMap ℂ (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω) c =
      TauCeti.NovikovSeries.single 0 (MvPowerSeries.C c)
    rw [TauCeti.NovikovSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hconst := translatedEulerCoefficientMap_complexConstant ω ωY R push exponent pairing
    bulk divisor constant ψ h
    ⟨algebraMap ℂ (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω) c, hc⟩ c hf
  refine hconst.trans ?_
  have hS : (@algebraMap ℂ S inferInstance (inferInstanceAs (Semiring S))
      (inferInstanceAs (Algebra ℂ S))) c =
      MvPowerSeries.C ((@algebraMap ℂ B inferInstance (inferInstanceAs (Semiring B))
        (inferInstanceAs (Algebra ℂ B))) c) :=
    @MvPowerSeries.algebraMap_apply σ ℂ B inferInstance (inferInstanceAs (Semiring B))
      (inferInstanceAs (Algebra ℂ B)) c
  rw [hS]
  apply congrArg MvPowerSeries.C
  rw [@TauCeti.NovikovSeries.algebraMap_apply (LaurentSeries ℂ) (LaurentSeries ℂ) MY _ ωY
    inferInstance (inferInstanceAs (Semiring (LaurentSeries ℂ)))
    (inferInstanceAs (Algebra (LaurentSeries ℂ) (LaurentSeries ℂ)))
    (algebraMap ℂ (LaurentSeries ℂ) c)]
  rw [@TauCeti.NovikovSeries.algebraMap_apply (LaurentSeries ℂ) ℂ MY _ ωY
    inferInstance (inferInstanceAs (Semiring (LaurentSeries ℂ)))
    (inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))) c]
  rw [Algebra.algebraMap_self, RingHom.id_apply]

end HodgeAtoms
