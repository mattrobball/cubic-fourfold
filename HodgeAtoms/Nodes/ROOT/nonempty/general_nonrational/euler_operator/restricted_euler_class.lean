module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import Mathlib.RingTheory.Henselian
public import Other.AlgebraicTopology.Singular.CohomologyZero
import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import TauCeti.Algebra.DirectSum.Ring
import TauCeti.AlgebraicGeometry.Scheme.Normal

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The restricted Euler class `c₁(T_Y) ⊗ 1 + 1 ⊗ u + Σ_{i>m} (1 - deg φ_i / 2) φ_i ⊗ t_i`
in `H^*(Y;C) ⊗_C Ĉ_Y`. The Chern class is `complexifiedTangentChernClass`, the rational class
of `tangentFirstChernClass` under the coefficient map, `1` is the degree-zero unit class
`Singular.cohomologyUnitZero`, the classes `φ_i` are the complexified Hodge basis classes,
and `u`, `t_i` are the coordinate variables of `Ĉ_Y` in Novikov degree zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_euler_class"]
noncomputable def restrictedEulerClass
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ) :
    (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ⊗[ℂ]
      TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A) :=
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
  let I : Type := Option {i : Fin (s + 1) // m < i.val}
  let Chat : Type := TauCeti.NovikovSeries (MvPowerSeries I ℂ)
    (↥(effectiveNumericalCurveClasses Y.structureMap))
    (energyOnEffectiveNumericalClasses Y.structureMap A)
  let compareC (r : ℕ) :
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) ≃ₗ[ℂ]
        Singular.Cohomology ℂ T r :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
  let uliftC (r : ℕ) :=
    (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans (compareC r)
  let toX := DirectSum.congrLinearEquiv (fun r => uliftC r)
  let φC : Fin (s + 1) → X := fun j => toX (φ j).val
  let c₁ : X := DirectSum.of (fun r => Singular.Cohomology ℂ T r) 2
    (complexifiedTangentChernClass Y)
  let u : Chat := TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)
  let t (i : {i : Fin (s + 1) // m < i.val}) : Chat :=
    TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i))
  let unit : X := DirectSum.of (fun r => Singular.Cohomology ℂ T r) 0
    (Singular.cohomologyUnitZero ℂ T)
  (c₁ ⊗ₜ[ℂ] (1 : Chat)) + (unit ⊗ₜ[ℂ] u) +
    ∑ i : {i : Fin (s + 1) // m < i.val},
      φC i.1 ⊗ₜ[ℂ] (((1 : ℂ) - (deg i.1 : ℂ) / 2) • t i)

end HodgeAtoms
