module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.charpoly_of_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Topology.UniformSpace.Matrix

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Polynomial
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_property

open HodgeAtoms

/-- For `P^4_C`, the off-diagonal Hodge subspace `V` vanishes and the
Euler triple-root condition holds with the actual characteristic
polynomials `g_Y = 1`, `m = dim V_Y = 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_property"]
theorem projectiveSpaceProperty
    {Y : SmoothProjectiveComplexVariety}
    (hY : Nonempty (Y.scheme ≅ ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ)))) :
    (hodgeClassSpaces Y).1.2 = ⊥ ∧
      TripleRootProperty Y ∧
      ∀ (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
          (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
          (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
          (deg : Fin (s + 1) → ℕ)
          (hφ : ∀ j, ∃ (p : ℕ)
            (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
            deg j = 2 * p ∧
              (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
          (hunit : (φ 0).val = DirectSum.of _ 0
            (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
              (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
                (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
          (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
          (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
          (L : ℕ)
          (e : Module.Basis (Fin (L + 1)) ℂ
            (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)),
        haveI : FiniteDimensional ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) := Module.Finite.of_basis e
        baseChangeCharpoly (K := ℂ) (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.structureMap))
          (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.energyOnEffectiveNumericalClasses Y.structureMap A)))
          (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
          (transportedHodgeSpaces Y).2 (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
          (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2 = 1 := by
  have hV : (hodgeClassSpaces Y).1.2 = ⊥ := by
    exact (projectiveSpaceSchemeHodgeSpan Y 4 hY).2
  have hTrans : (transportedHodgeSpaces Y).2 = ⊥ := by
    unfold transportedHodgeSpaces
    rw [hV, Submodule.map_bot]
  have hG : ∀ (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
      (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
      (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
      (deg : Fin (s + 1) → ℕ)
      (hφ : ∀ j, ∃ (p : ℕ)
        (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
        deg j = 2 * p ∧
          (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
      (hunit : (φ 0).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
      (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
      (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
      (L : ℕ)
      (e : Module.Basis (Fin (L + 1)) ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)),
    haveI : FiniteDimensional ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) := Module.Finite.of_basis e
    baseChangeCharpoly (K := ℂ) (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.structureMap))
      (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.energyOnEffectiveNumericalClasses Y.structureMap A)))
      (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
      (transportedHodgeSpaces Y).2 (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
      (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2 = 1 := by
    intro A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    haveI : FiniteDimensional ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) := Module.Finite.of_basis e
    -- S is ⊥, so empty matrix charpoly is 1
    have hS : (transportedHodgeSpaces Y).2 = ⊥ := hTrans
    -- empty basis of ⊥
    have bbot : Module.Basis (Fin 0) ℂ (↥(⊥ : Submodule ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))) :=
      Module.Basis.empty _
    have eeq : (↥(transportedHodgeSpaces Y).2) ≃ₗ[ℂ] (↥(⊥ : Submodule ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))) :=
      LinearEquiv.ofEq _ _ hS
    have b : Module.Basis (Fin 0) ℂ (↥(transportedHodgeSpaces Y).2) := bbot.map eeq.symm
    have hmat := baseChangeCharpoly_eq_matrix_charpoly (K := ℂ)
      (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.structureMap))
        (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.energyOnEffectiveNumericalClasses Y.structureMap A)))
      (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
      (J := Fin 0) (S := (transportedHodgeSpaces Y).2)
      (κ := scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
      (hκ := (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2)
      (b := b) (N := (0 : Matrix (Fin 0) (Fin 0) (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.structureMap))
        (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.energyOnEffectiveNumericalClasses Y.structureMap A))))
      (by intro j; exact Fin.elim0 j)
    have hchar : (0 : Matrix (Fin 0) (Fin 0) (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.structureMap))
        (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.energyOnEffectiveNumericalClasses Y.structureMap A))).charpoly = 1 :=
      Matrix.charpoly_isEmpty
    rw [hmat, hchar]
  have hTriple : TripleRootProperty Y := by
    intro A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    haveI : FiniteDimensional ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) := Module.Finite.of_basis e
    have hg : baseChangeCharpoly (K := ℂ) (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.structureMap))
        (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.energyOnEffectiveNumericalClasses Y.structureMap A)))
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).2 (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
        (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2 = 1 :=
      hG A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    -- Goal is StarCondition f g _ _ with g = 1 by hg
    dsimp only [StarCondition]
    rw [hg]
    exact ⟨one_dvd _, one_dvd _, one_dvd _⟩
  exact ⟨hV, hTriple, hG⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_property
