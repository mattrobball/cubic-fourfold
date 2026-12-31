module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.constant_scalar
import TauCeti.RingTheory.Subring.Basic

public section

open scoped MvPowerSeries.WithPiTopology Classical

namespace HodgeAtoms

variable {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype U] [Fintype J]
  (ω : M →+ ℝ) (ωY : MY →+ ℝ)

local notation "Amb" => TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω
local notation "B" => TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY
local notation "S" => MvPowerSeries σ B

/-- Step 2 packaging for `translatedEulerMatrices`: on the finite homogeneous
subring of `CoefficientRingsData` over `ℂ`, the inclusion into the completed
Novikov ring and the restriction of a translated Euler coefficient map `ψ0`
(from a subring `R0` containing the finite homogeneous subring) are
`ℂ`-algebra maps for the algebra structure induced by `Subring.algebraOfMem`.
The inclusion is injective, the complex constants map into the subring along
the Novikov and `MvPowerSeries` constant embeddings, and `ψ0` fixes complex
scalars. No injectivity of `ψ0` is assumed. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.scalar_packaging"]
theorem translatedEulerFiniteHomogeneousScalarPackaging
    (curveDegree : M →+ ℤ) (variableWeight : U → ℤ)
    (data : CoefficientRingsData M U ℂ ω curveDegree variableWeight)
    (R0 : Subring Amb) (hle : data.finiteHomogeneous ≤ R0)
    (push : M →+ MY) (exponent : M →+ ℤ) (pairing : J → M →+ ℂ)
    (bulk : U → S) (divisor : J → S) (constant : J → ℂ)
    (ψ0 : R0 →+* S)
    (hψ : IsTranslatedEulerCoefficientMap ω ωY R0 push exponent pairing bulk divisor
      constant ψ0) :
    ∃ (inst : Algebra ℂ ↥data.finiteHomogeneous)
      (ι : @AlgHom ℂ ↥data.finiteHomogeneous Amb _ _ _ inst _)
      (ψa : @AlgHom ℂ ↥data.finiteHomogeneous S _ _ (inferInstance : Semiring S) inst
        (inferInstance : Algebra ℂ S)),
      (∀ x, ι x = x.1) ∧
      (∀ x, ψa x = ψ0 ⟨x.1, hle x.2⟩) ∧
      Function.Injective ι ∧
      (∀ c : ℂ, ((@algebraMap ℂ ↥data.finiteHomogeneous _ _ inst c :
          ↥data.finiteHomogeneous) : Amb) = algebraMap ℂ Amb c) ∧
      (∀ c : ℂ, ψa (@algebraMap ℂ ↥data.finiteHomogeneous _ _ inst c) =
        (@algebraMap ℂ S _ (inferInstance : Semiring S)
          (inferInstance : Algebra ℂ S)) c) ∧
      Function.Injective (algebraMap ℂ Amb) := by
  classical
  -- The complex constants lie in the finite homogeneous subring: one
  -- weight-zero summand, by the membership criterion of `CoefficientRingsData`.
  have hmem : ∀ c : ℂ, algebraMap ℂ Amb c ∈ data.finiteHomogeneous := by
    intro c
    rw [data.finiteHomogeneous_mem_iff]
    refine ⟨1, fun _ => algebraMap ℂ Amb c, fun _ => 0, fun _ => ⟨?_, ?_⟩, by simp⟩
    · intro β
      rw [TauCeti.NovikovSeries.algebraMap_apply]
      by_cases hβ : β = 0
      · subst hβ
        rw [TauCeti.NovikovSeries.coeff_single_same]
        refine ⟨MvPolynomial.C c, ?_⟩
        simp [MvPowerSeries.algebraMap_apply]
      · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ]
        exact ⟨0, map_zero _⟩
    · intro β J hne
      by_cases hβ : β = 0
      · subst hβ
        rw [TauCeti.NovikovSeries.algebraMap_apply,
          TauCeti.NovikovSeries.coeff_single_same] at hne
        have hJ : J = 0 := by
          by_contra hJ
          apply hne
          rw [MvPowerSeries.algebraMap_apply]
          exact MvPowerSeries.coeff_C_of_ne_zero hJ _
        simp [hJ]
      · rw [TauCeti.NovikovSeries.algebraMap_apply,
          TauCeti.NovikovSeries.coeff_single_of_ne hβ] at hne
        simp at hne
  -- The constant embedding into the completed Novikov ring.
  have hconstAmb : ∀ c : ℂ, algebraMap ℂ Amb c =
      TauCeti.NovikovSeries.single 0 (MvPowerSeries.C c) := by
    intro c
    rw [TauCeti.NovikovSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    simp
  -- The same constant, read in the target ring `S`.
  have hconstS : ∀ c : ℂ,
      (@algebraMap ℂ S _ (inferInstance : Semiring S)
        (inferInstance : Algebra ℂ S)) c =
      MvPowerSeries.C ((@algebraMap (LaurentSeries ℂ) B _ _
          TauCeti.NovikovSeries.instAlgebra)
        (algebraMap ℂ (LaurentSeries ℂ) c)) := by
    intro c
    simp only [MvPowerSeries.algebraMap_apply, TauCeti.NovikovSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  -- The induced algebra structure on the subring, and its scalar formula.
  have hcoe : ∀ c : ℂ,
      ((@algebraMap ℂ ↥data.finiteHomogeneous _ _
          (Subring.algebraOfMem data.finiteHomogeneous hmem) c :
        ↥data.finiteHomogeneous) : Amb) = algebraMap ℂ Amb c :=
    fun c => Subring.coe_algebraMap_algebraOfMem hmem c
  -- `ψ0` fixes complex scalars in `R0`, by `translatedEulerCoefficientMap_complexConstant`.
  have hψconst : ∀ c : ℂ, ψ0 ⟨algebraMap ℂ Amb c, hle (hmem c)⟩ =
      (@algebraMap ℂ S _ (inferInstance : Semiring S)
        (inferInstance : Algebra ℂ S)) c := by
    intro c
    rw [hconstS c]
    exact translatedEulerCoefficientMap_complexConstant ω ωY R0 push exponent pairing
      bulk divisor constant ψ0 hψ _ c (hconstAmb c)
  letI : Algebra ℂ ↥data.finiteHomogeneous :=
    Subring.algebraOfMem data.finiteHomogeneous hmem
  refine ⟨Subring.algebraOfMem data.finiteHomogeneous hmem,
    { toRingHom := data.finiteHomogeneous.subtype, commutes' := fun c => hcoe c },
    { toRingHom := ψ0.comp (Subring.inclusion hle), commutes' := ?_ },
    ?_, ?_, ?_, hcoe, ?_, ?_⟩
  · intro c
    have hincl : Subring.inclusion hle
        (@algebraMap ℂ ↥data.finiteHomogeneous _ _
          (Subring.algebraOfMem data.finiteHomogeneous hmem) c) =
        ⟨algebraMap ℂ Amb c, hle (hmem c)⟩ :=
      Subtype.ext (hcoe c)
    have h2 := hψconst c
    rw [← hincl] at h2
    exact h2
  · intro x
    rfl
  · intro x
    rfl
  · intro a b hab
    exact Subtype.ext hab
  · intro c
    apply AlgHom.commutes
  · intro a b hab
    have key : ∀ c : ℂ, MvPowerSeries.coeff 0 ((algebraMap ℂ Amb c).coeff 0) = c := by
      intro c
      rw [hconstAmb c, TauCeti.NovikovSeries.coeff_single_same]
      simp
    have h2 := congrArg (fun s : Amb => MvPowerSeries.coeff 0 (s.coeff 0)) hab
    rw [key a, key b] at h2
    exact h2

end HodgeAtoms
