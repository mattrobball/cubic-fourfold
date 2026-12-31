module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_euler_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.unit_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixed_classes
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.actual_tangent_first_chern_class_tc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The restricted Euler class equals `c₁ ⊗ 1 + φ₀ ⊗ u + Σ_{i>m} (1 - k_i) φ_i ⊗ t_i`, with `c₁` the
class of the determinant of the tangent sheaf read through the coefficient comparisons, `φ₀` the
unit basis class and `deg φ_i = 2 k_i`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.euler_class_comparison"]
theorem restrictedEulerClass_eq_coefficient_form
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hk : ∀ i, 2 ≤ k i ∧ deg i.1 = 2 * k i) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
    let V : Type := Option {i : Fin (s + 1) // m < i.val}
    let Chat : Type := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let HC' : ℕ → Type := fun r =>
      ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
    let φC : Fin (s + 1) → X := fun j => complexPointULiftToBetti Y.over (φ j).val
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let c₁ : X :=
      complexPointULiftToBetti Y.over (DirectSum.of HC' 2 (actualTangentFirstChernClassTC Y N))
    let coordinate (v : V) : Chat :=
      TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v)
    restrictedEulerClass Y A s m φ deg =
      c₁ ⊗ₜ[ℂ] (1 : Chat) + φC 0 ⊗ₜ[ℂ] coordinate none +
        ∑ i : {i : Fin (s + 1) // m < i.val},
          φC i.1 ⊗ₜ[ℂ] (((1 : ℤ) - (k i : ℤ)) • coordinate (some i)) := by
  intro T X V Chat HC' φC N c₁ coordinate
  have toX_of : ∀ (r : ℕ) (a : HC' r),
      complexPointULiftToBetti Y.over (DirectSum.of HC' r a) =
        DirectSum.of (fun r => Singular.Cohomology ℂ T r) r
          (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
            (complexBettiCompare T r)) a) := by
    intro r a
    exact DFinsupp.mapRange_single (hf := fun r =>
      ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
        (complexBettiCompare T r)).map_zero)
  have h1 : DirectSum.of (fun r => Singular.Cohomology ℂ T r) 2
      (complexifiedTangentChernClass Y) = c₁ := by
    change _ =
      complexPointULiftToBetti Y.over (DirectSum.of HC' 2 (actualTangentFirstChernClassTC Y N))
    refine Eq.trans ?_ (toX_of 2 _).symm
    exact congrArg _ (tangentChernClass_comparison Y).symm
  have h2 : DirectSum.of (fun r => Singular.Cohomology ℂ T r) 0
      (Singular.cohomologyUnitZero ℂ T) = φC 0 := by
    change _ = complexPointULiftToBetti Y.over (φ 0).val
    rw [hunit]
    refine Eq.trans ?_ (toX_of 0 _).symm
    exact congrArg _ (unitClass_comparison Y).symm
  have h3 : ∀ i : {i : Fin (s + 1) // m < i.val},
      ((1 : ℂ) - (deg i.1 : ℂ) / 2) • coordinate (some i) =
        ((1 : ℤ) - (k i : ℤ)) • coordinate (some i) := by
    intro i
    rw [← Int.cast_smul_eq_zsmul ℂ]
    congr 1
    rw [(hk i).2]
    push_cast
    ring
  unfold restrictedEulerClass
  dsimp only
  rw [h1, h2]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [ulift_total_comparison_eq Y (φ i.1).val, h3 i])

end HodgeAtoms
