module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_euler_class
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- If the bulk basis classes are homogeneous of degree `deg`, the restricted Euler class is a sum
of a degree-two class, a degree-zero class times `u`, and degree `deg r` classes times
`(1 - deg r / 2) t_r`. -/
theorem restrictedEulerClass_homogeneous_decomposition
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ x, (φ j).val = DirectSum.of _ (deg j) x) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let Chat : Type := TauCeti.NovikovSeries
      (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    ∃ (c : Singular.Cohomology ℂ T 2) (o : Singular.Cohomology ℂ T 0)
      (w : ∀ r : {i : Fin (s + 1) // m < i.val}, Singular.Cohomology ℂ T (deg r.1)),
      restrictedEulerClass Y A s m φ deg =
        (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 2 c ⊗ₜ[ℂ] (1 : Chat)) +
        (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0 o ⊗ₜ[ℂ]
          (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none) : Chat)) +
        ∑ r : {i : Fin (s + 1) // m < i.val},
          DirectSum.of (fun n => Singular.Cohomology ℂ T n) (deg r.1) (w r) ⊗ₜ[ℂ]
            (((1 : ℂ) - (deg r.1 : ℂ) / 2) •
              (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some r)) : Chat)) := by
  intro T Chat
  let compareC (r : ℕ) :
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) ≃ₗ[ℂ]
        Singular.Cohomology ℂ T r :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
  let uliftC (r : ℕ) :=
    (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans (compareC r)
  let toX := DirectSum.congrLinearEquiv (fun r => uliftC r)
  have hw : ∀ r : {i : Fin (s + 1) // m < i.val}, ∃ w : Singular.Cohomology ℂ T (deg r.1),
      toX (φ r.1).val = DirectSum.of (fun n => Singular.Cohomology ℂ T n) (deg r.1) w := by
    intro r
    obtain ⟨x, hval⟩ := hφ r.1
    rw [hval]
    refine ⟨uliftC (deg r.1) x, ?_⟩
    change DirectSum.congrLinearEquiv _ _ = _
    rw [DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  choose w hw using hw
  refine ⟨complexifiedTangentChernClass Y, Singular.cohomologyUnitZero ℂ T, w, ?_⟩
  unfold restrictedEulerClass
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hw r]

end HodgeAtoms
