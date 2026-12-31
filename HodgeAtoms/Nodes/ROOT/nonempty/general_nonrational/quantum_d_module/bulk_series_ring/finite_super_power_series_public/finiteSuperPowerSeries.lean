module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.novikov_numerical_character_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coefficient_derivation

public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.RingTheory.NovikovSeries.Grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.RingTheory.Derivation.Lie
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical

open HodgeAtoms

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)



-- Keep the local abbreviations in the instantiated coefficient-family statements.
set_option cleanup.letToHave false in
/-- The finite bulk coordinates of a smooth projective complex variety give the
graded Novikov-coefficient super power series and their coordinate and divisor operators. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series"]
theorem finiteSuperPowerSeries
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A)
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ)
    (_hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (_hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let R := novikovRing ℂ Y.over N A hA
    letI : Module ℂ R := Algebra.toModule
    let g := novikov_ring.actualNovikovGrading Y.over N
    let energy := energyOnEffectiveNumericalClasses Y.over.hom A
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
    let d : Fin (L + 1) → ℤ := fun i => 2 - (deg i : ℤ)
    let ε : Fin (L + 1) → ZMod 2 := fun i => (deg i : ZMod 2)
    let pairing := Classical.choose (numericalPairing Y.over N).2
    ∃ grading : GradedAlgebra pieces,
      letI := grading
      ∃ (evenCoefficients : ∀ w : ℤ, Odd w → pieces w = ⊥)
        (coordinateParity : ∀ i, (d i : ZMod 2) = ε i),
        (∀ (a b : R) (β : effectiveNumericalCurveClasses Y.over.hom),
          {p : effectiveNumericalCurveClasses Y.over.hom ×
              effectiveNumericalCurveClasses Y.over.hom |
            p.1 + p.2 = β ∧ a.1.coeff p.1 ≠ 0 ∧ b.1.coeff p.2 ≠ 0}.Finite) ∧
        (type_of% (superPowerSeriesAlgebra (R := R) pieces d ε evenCoefficients coordinateParity)) ∧
        (∀ i, type_of% (coordinateDerivations (R := R) pieces d ε evenCoefficients coordinateParity i)) ∧
        ∀ ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
          ∃ (D : Derivation ℂ R R)
            (hD : ∀ (w : ℤ) (a : R), a ∈ pieces w → D a ∈ pieces w),
            (∀ (a : R) (β : effectiveNumericalCurveClasses Y.over.hom),
              (D a).1.coeff β = pairing ξ β.1 * a.1.coeff β) ∧
            (type_of% (signedCoefficientFamily_coefficient_derivation (R := R) pieces d ε
              evenCoefficients coordinateParity D hD)) := by
  intro N R g energy pieces d ε pairing
  have hGr : Nonempty (GradedAlgebra pieces) := by
    dsimp only [pieces, R, novikovRing]
    exact finiteDegreeSubalgebra_gradedAlgebra (R := ℂ) g energy
  let grading : GradedAlgebra pieces := Classical.choice hGr
  have evenCoefficients : ∀ w : ℤ, Odd w → pieces w = ⊥ := by
    intro w hw
    rw [Submodule.eq_bot_iff]
    intro a ha
    apply Subtype.ext
    ext β
    by_contra hne
    have hg : g β = w := (TauCeti.NovikovSeries.mem_gradeBy_iff.mp ha)
      (TauCeti.NovikovSeries.mem_support.mpr hne)
    obtain ⟨r, hr⟩ := actualNovikovGrading_even Y.over N β
    change g β = r + r at hr
    obtain ⟨k, hk⟩ := hw
    omega
  have coordinateParity : ∀ i, (d i : ZMod 2) = ε i := by
    intro i
    simp only [d, ε, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_sub]
    exact CharTwo.neg_eq _
  have hFinite : ∀ (a b : R) (β : effectiveNumericalCurveClasses Y.over.hom),
      {p : effectiveNumericalCurveClasses Y.over.hom ×
          effectiveNumericalCurveClasses Y.over.hom |
        p.1 + p.2 = β ∧ a.1.coeff p.1 ≠ 0 ∧ b.1.coeff p.2 ≠ 0}.Finite := by
    intro a b β
    exact TauCeti.NovikovSeries.finite_setOf_add_eq a.1 b.1 β
  refine ⟨grading, evenCoefficients, coordinateParity, hFinite, ?_, ?_, ?_⟩
  · exact @superPowerSeriesAlgebra R _ _ pieces grading (Fin (L + 1)) _ _ d ε
      evenCoefficients coordinateParity
  · intro i
    exact @coordinateDerivations ℂ R _ _ _ pieces grading (Fin (L + 1)) _ _ d ε
      evenCoefficients coordinateParity i
  · intro ξ
    have hDeriv := novikovNumericalCharacterDerivation Y A hA ξ
    let D : Derivation ℂ R R := Classical.choose hDeriv
    have hD_coeff : ∀ (a : R) (β : effectiveNumericalCurveClasses Y.over.hom),
        (D a).1.coeff β = pairing ξ β.1 * a.1.coeff β :=
      Classical.choose_spec hDeriv
    have hD : ∀ (w : ℤ) (a : R), a ∈ pieces w → D a ∈ pieces w := by
      intro w a ha
      rw [Submodule.mem_comap]
      rw [TauCeti.NovikovSeries.mem_gradeBy_iff]
      intro β hβ
      have hne : (D a).1.coeff β ≠ 0 := TauCeti.NovikovSeries.mem_support.mp hβ
      rw [hD_coeff a β] at hne
      have ha_ne : a.1.coeff β ≠ 0 := right_ne_zero_of_mul hne
      exact (TauCeti.NovikovSeries.mem_gradeBy_iff.mp ha)
        (TauCeti.NovikovSeries.mem_support.mpr ha_ne)
    exact ⟨D, hD, hD_coeff,
      @signedCoefficientFamily_coefficient_derivation ℂ R _ _ _ pieces grading
        (Fin (L + 1)) _ _ d ε evenCoefficients coordinateParity D hD⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
