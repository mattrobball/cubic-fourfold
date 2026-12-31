module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.star_condition
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly.api

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The Euler triple-root property `P` of `Y`: for every choice of data, with `f_Y` and `g_Y` the
characteristic polynomials of the restricted quantum Euler operator on `A_Y ⊗_ℂ Ĉ_Y` and
`V_Y ⊗_ℂ Ĉ_Y`, the polynomial `g_Y` divides `f_Y ^ m`, `(f_Y') ^ m` and `(f_Y'') ^ m`, where
`m = deg g_Y = dim V_Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_property"]
def TripleRootProperty (Y : SmoothProjectiveComplexVariety) : Prop :=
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
    StarCondition
      (baseChangeCharpoly (K := ℂ) (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A)))
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).1 (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
        (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).1)
      (baseChangeCharpoly (K := ℂ) (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A)))
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).2 (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
        (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2)
      (baseChangeCharpoly_monic (K := ℂ) (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A)))
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) _ _ _)
      (baseChangeCharpoly_monic (K := ℂ) (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A)))
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) _ _ _)

end HodgeAtoms
