module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.RingTheory.Ideal.Height
import HodgeAtoms.Nodes.def.chow.ord_norm.norm_length
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import TauCeti.RingTheory.Length.Determinant
import TauCeti.RingTheory.Localization.FiniteDimensional
import Mathlib.Tactic

/-!
# The order of vanishing of a norm (Stacks 02MJ)

Let `A` be a Noetherian local domain of dimension at most one and `A ⊆ B` a finite extension of
domains, with fraction fields `K ⊆ L`. Then `B` is semi-local, and for every nonzero `y ∈ L`,
`ord_A(Nm_{L/K}(y)) = ∑ᵢ [κ(𝔪ᵢ) : κ(𝔪_A)] · ord_{B_{𝔪ᵢ}}(y)` over the maximal ideals `𝔪ᵢ` of `B`.
Orders of vanishing are Mathlib's `Ring.ordFrac`, read as integers through `WithZero.log`.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b, StacksFrontier/RingTheory/OrderOfVanishing/Degree.lean
and StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean, Apache-2.0.
-/

@[expose] public section

namespace HodgeAtoms.Ring

/-- The localisation `B_𝔭` of a finite extension `B` of a domain `A` of Krull dimension at most
one, at a prime `𝔭`, has Krull dimension at most one. -/
theorem krullDimLE_one_localization_atPrime_of_finite (A B : Type*) [CommRing A]
    [IsDomain A] [Ring.KrullDimLE 1 A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] (p : Ideal B) [p.IsPrime] :
    Ring.KrullDimLE 1 (Localization.AtPrime p) := by
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have : Ring.DimensionLEOne A := ⟨fun {p} hp _ => Ideal.isMaximal_of_isPrime_of_ne_bot p hp⟩
  have : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_isIntegral (R := A) B
  rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p]
  exact le_trans Ideal.height_le_ringKrullDim_of_isPrime
    (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 B))

/-- A finite extension `B` of a local ring `A` has only finitely many maximal ideals: each lies
over the maximal ideal of `A`, and only finitely many primes of `B` do. -/
theorem finite_maximalSpectrum_of_finite (A B : Type*) [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] : Finite (MaximalSpectrum B) := by
  have hfin : ((IsLocalRing.maximalIdeal A).primesOver B).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  have : Finite ((IsLocalRing.maximalIdeal A).primesOver B) := hfin.to_subtype
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  refine Finite.of_injective (β := (IsLocalRing.maximalIdeal A).primesOver B)
    (fun m => ⟨m.asIdeal, m.isMaximal.isPrime, ⟨(IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) m.asIdeal)).symm⟩⟩) ?_
  intro m n h
  exact MaximalSpectrum.ext (congrArg Subtype.val h)

set_option linter.deprecated false in
/-- **The order of vanishing of a norm** (Stacks 02MJ). Let `A` be a Noetherian local domain of
dimension at most one and `A ⊆ B` a finite extension of domains, with fraction fields `K ⊆ L`.
Then `B` has finitely many maximal ideals `𝔪ᵢ`, and for every nonzero `y ∈ L`,
`ord_A(Nm_{L/K}(y)) = ∑ᵢ [κ(𝔪ᵢ) : κ(𝔪_A)] · ord_{B_{𝔪ᵢ}}(y)`, where `B_{𝔪ᵢ}` sits in `L` as a
localization of `B`. -/
@[blueprint "def.chow.ord_norm"]
theorem ordFrac_norm_eq_finsum_inertiaDeg_mul
    (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [IsLocalRing A] [Ring.KrullDimLE 1 A]
    [Algebra A B] [Module.Finite A B] (hAB : Function.Injective (algebraMap A B))
    (K L : Type*) [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L] :
    Finite (MaximalSpectrum B) ∧
      ∀ y : L, y ≠ 0 →
        WithZero.log (Ring.ordFrac A (Algebra.norm K y)) =
          ∑ᶠ v : MaximalSpectrum B, (v.asIdeal.inertiaDeg A : ℤ) *
            letI : Algebra (Localization.AtPrime v.asIdeal) L :=
              IsLocalization.localizationAlgebraOfSubmonoidLe _ _ v.asIdeal.primeCompl
                (nonZeroDivisors B) v.asIdeal.primeCompl_le_nonZeroDivisors
            haveI : IsScalarTower B (Localization.AtPrime v.asIdeal) L :=
              IsLocalization.localization_isScalarTower_of_submonoid_le _ _
                v.asIdeal.primeCompl (nonZeroDivisors B) v.asIdeal.primeCompl_le_nonZeroDivisors
            haveI : IsFractionRing (Localization.AtPrime v.asIdeal) L :=
              IsFractionRing.isFractionRing_of_isDomain_of_isLocalization v.asIdeal.primeCompl _ _
            haveI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
            haveI := krullDimLE_one_localization_atPrime_of_finite A B v.asIdeal
            WithZero.log (Ring.ordFrac (Localization.AtPrime v.asIdeal) y) := by
  classical
  have hfin : Finite (MaximalSpectrum B) := finite_maximalSpectrum_of_finite A B
  refine ⟨hfin, fun y hy => ?_⟩
  have : Module.Finite K L := TauCeti.IsFractionRing.finiteDimensional_of_finite A B K L
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let algL : ∀ v : MaximalSpectrum B, Algebra (Localization.AtPrime v.asIdeal) L := fun v =>
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ v.asIdeal.primeCompl (nonZeroDivisors B)
      v.asIdeal.primeCompl_le_nonZeroDivisors
  have towL : ∀ v : MaximalSpectrum B, IsScalarTower B (Localization.AtPrime v.asIdeal) L :=
    fun v => IsLocalization.localization_isScalarTower_of_submonoid_le _ _
      v.asIdeal.primeCompl (nonZeroDivisors B) v.asIdeal.primeCompl_le_nonZeroDivisors
  have fracL : ∀ v : MaximalSpectrum B, IsFractionRing (Localization.AtPrime v.asIdeal) L :=
    fun v => IsFractionRing.isFractionRing_of_isDomain_of_isLocalization v.asIdeal.primeCompl _ _
  have kdL : ∀ v : MaximalSpectrum B, Ring.KrullDimLE 1 (Localization.AtPrime v.asIdeal) :=
    fun v => krullDimLE_one_localization_atPrime_of_finite A B v.asIdeal
  rw [NormOrd.ord_norm_eq_sum_inertiaDeg_mul_ord A B K L hAB y hy _ rfl
    (Algebra.norm_ne_zero_iff.mpr hy), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := v.isMaximal
  have : v.asIdeal.LiesOver (IsLocalRing.maximalIdeal A) :=
    ⟨(IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) v.asIdeal)).symm⟩
  congr 2
  exact Ideal.inertiaDeg'_eq_inertiaDeg _ _

end HodgeAtoms.Ring
