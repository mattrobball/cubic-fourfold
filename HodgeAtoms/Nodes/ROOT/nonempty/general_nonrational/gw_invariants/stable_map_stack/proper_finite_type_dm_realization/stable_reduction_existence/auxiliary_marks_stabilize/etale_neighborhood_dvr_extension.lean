module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import StacksFrontier.RingTheory.Etale.LocalRingPropertyList
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.stabilize_from_prestable_model.chosen_place_of_dominating_dvr

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- The local ring of an étale algebra over a discrete valuation ring at a prime above the
maximal ideal is the local ring of a finite extension of discrete valuation rings. -/
theorem exists_finiteDVRExtension_localization_of_etale (R K B : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing B] [Algebra R B] [Algebra.Etale R B] (q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap R B) = IsLocalRing.maximalIdeal R) :
    ∃ (E : TauCeti.FiniteDVRExtension R K) (_ : Algebra B E.localRing),
      IsLocalization.AtPrime E.localRing q ∧ IsScalarTower R B E.localRing := by
  have hm := IsDiscreteValuationRing.not_a_field R
  have hd0 : IsDomain (Localization.AtPrime (IsLocalRing.maximalIdeal R)) :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)
  have hv0 : IsDiscreteValuationRing (Localization.AtPrime (IsLocalRing.maximalIdeal R)) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hm _
  obtain ⟨hdom, hdvr⟩ := (Stacks.isDiscreteValuationRing_localizationAtPrime_iff_of_etale
    (IsLocalRing.maximalIdeal R) q hq).1 ⟨hd0, hv0⟩
  let A := Localization.AtPrime q
  let L := FractionRing A
  have hloc : IsLocalHom (algebraMap R A) := ⟨fun r hr => by
    by_contra h
    have h1 : algebraMap R B r ∈ q := by
      have : r ∈ q.comap (algebraMap R B) := hq ▸ (IsLocalRing.mem_maximalIdeal r).2 h
      exact this
    rw [IsScalarTower.algebraMap_apply R B A] at hr
    exact (IsLocalRing.mem_maximalIdeal _).1
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).2 h1) hr⟩
  have hflat : Module.Flat R A := Module.Flat.trans R B A
  have hff : Module.FaithfullyFlat R A := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hRA : Function.Injective (algebraMap R A) := FaithfulSMul.algebraMap_injective R A
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp hRA
  let : Algebra K L := (IsFractionRing.lift hRL).toAlgebra
  have : IsScalarTower R K L :=
    .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hRL x).symm
  have u1 : Algebra.FormallyUnramified B A := .of_isLocalization q.primeCompl
  have u2 : Algebra.FormallyUnramified A L := .of_isLocalization (nonZeroDivisors A)
  have u3 : Algebra.FormallyUnramified R A := .comp R B A
  have u4 : Algebra.FormallyUnramified R L := .comp R A L
  have u5 : Algebra.FormallyUnramified K L := .of_restrictScalars R K L
  have f1 : Algebra.EssFiniteType B A := .of_isLocalization A q.primeCompl
  have f2 : Algebra.EssFiniteType A L := .of_isLocalization L (nonZeroDivisors A)
  have f3 : Algebra.EssFiniteType R A := .comp R B A
  have f4 : Algebra.EssFiniteType R L := .comp R A L
  have f5 : Algebra.EssFiniteType K L := .of_comp R K L
  have : FiniteDimensional K L := Algebra.FormallyUnramified.finite_of_free K L
  have : Algebra.IsSeparable K L := Algebra.FormallyUnramified.isSeparable K L
  obtain ⟨P, hP, hPR, i, hi, htR, htL⟩ := chosen_place_of_dominating_dvr R K L A
  exact ⟨{ extensionField := L
           prime := P
           prime_isMaximal := hP
           prime_liesOver := hPR
           localRing := A
           localRingClosureAlgebra := i
           localRingIsLocalization := hi
           localRingTower := htR
           fractionTower := htL },
    inferInstanceAs (Algebra B A), inferInstanceAs (IsLocalization.AtPrime A q),
    inferInstanceAs (IsScalarTower R B A)⟩

/-- **Étale neighbourhoods of the closed point of a trait are dominated by finite extensions.**
Let `R` be a discrete valuation ring with fraction field `K`, `W` étale over `Spec R` and `w` a
point of `W` with values in a field, lying over the closed point. There is a finite separable
extension of `K` with a chosen place above `R` whose local ring maps to `W` over `R` in such a
way that `w` factors through its closed point. -/
theorem exists_finiteDVRExtension_of_etale_neighborhood (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {W : Scheme.{u}} (e : W ⟶ Spec (.of R)) [Etale e] {Ω : Type u} [Field Ω]
    (w : Spec (.of Ω) ⟶ W)
    (hw : e (w (IsLocalRing.closedPoint Ω)) = IsLocalRing.closedPoint R) :
    ∃ (E : TauCeti.FiniteDVRExtension R K) (t : Spec (.of E.localRing) ⟶ W)
      (s' : Spec (.of Ω) ⟶ Spec (.of E.localRing)),
      t ≫ e = Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ∧ s' ≫ t = w ∧
        s' (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint E.localRing := by
  obtain ⟨B, j, hj, hwj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := w (IsLocalRing.closedPoint Ω)) (U := ⊤) trivial
  have hrange : Set.range w ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint Ω)]
  obtain ⟨χ, hχ⟩ := Spec.map_surjective (IsOpenImmersion.lift j w hrange)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ e)
  have hχj : Spec.map χ ≫ j = w := by rw [hχ, IsOpenImmersion.lift_fac]
  let : Algebra R B := φ.hom.toAlgebra
  have : Algebra.Etale R B := by
    have h : Etale (Spec.map φ) := hφ ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 h
  let q : Ideal B := RingHom.ker χ.hom
  have hqp : q.IsPrime := RingHom.ker_isPrime _
  have hq : q.comap (algebraMap R B) = IsLocalRing.maximalIdeal R := by
    have h1 : (Spec.map χ ≫ Spec.map φ) (IsLocalRing.closedPoint Ω) =
        IsLocalRing.closedPoint R := by
      have h0 : Spec.map χ ≫ Spec.map φ = w ≫ e := by rw [hφ, ← Category.assoc, hχj]
      exact (congrArg (fun g : Spec (.of Ω) ⟶ Spec (.of R) => g (IsLocalRing.closedPoint Ω))
        h0).trans hw
    have h2 := congrArg PrimeSpectrum.asIdeal h1
    rw [← Spec.map_comp] at h2
    ext r
    have h3 := congrArg (r ∈ ·) h2
    have h4 : (χ.hom (φ.hom r) ∈ IsLocalRing.maximalIdeal Ω) =
        (r ∈ IsLocalRing.maximalIdeal R) := h3
    rw [← h4, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact Iff.rfl
  obtain ⟨E, i, hi, hT⟩ := exists_finiteDVRExtension_localization_of_etale R K B q hq
  have hu : ∀ y : q.primeCompl, IsUnit (χ.hom y) := fun y =>
    isUnit_iff_ne_zero.2 fun h => y.2 h
  let l : E.localRing →+* Ω := IsLocalization.lift hu
  have hl : l.comp (algebraMap B E.localRing) = χ.hom := IsLocalization.lift_comp hu
  have hlloc : IsLocalHom l := ⟨fun a ha => by
    obtain ⟨b, y, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl a
    refine (IsLocalization.AtPrime.isUnit_mk'_iff E.localRing q b y).2 fun hb => ?_
    have h1 : l (IsLocalization.mk' E.localRing b y) * χ.hom y = χ.hom b := by
      rw [← hl, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec]
    exact (ha.mul (hu y)).ne_zero (h1.trans hb)⟩
  refine ⟨E, Spec.map (CommRingCat.ofHom (algebraMap B E.localRing)) ≫ j,
    Spec.map (CommRingCat.ofHom l), ?_, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp]
    congr 1
    ext r
    exact (IsScalarTower.algebraMap_apply R B E.localRing r).symm
  · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hl]
    exact hχj
  · exact IsLocalRing.comap_closedPoint l

end HodgeAtoms.Stack
