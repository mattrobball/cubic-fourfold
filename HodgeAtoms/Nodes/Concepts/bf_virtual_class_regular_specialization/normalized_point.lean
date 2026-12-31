module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.grouped_axis
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- Compute each strict axis separately by summing first over the finite
fibre, then over its prime divisors. The signed difference is the sum of
the grouped principal coefficients at the target. -/
theorem regularSpecialization_normalizedPoint (k : Type) [Field k] {X Z Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [Z.Over (Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i]
    (p : Z ⟶ Y) [p.IsOver (Spec (.of k))] [IsFinite p]
    (f g : X.functionFieldˣ) (S : Finset X) (hS : ∀ y ∈ S, Order.coheight y = 1)
    (hsupp : ∀ y : X,
      (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g : X.functionField) y ≠ 0) → y ∈ S)
    (u v : ∀ y : S, (X.presheaf.stalk y.1)ˣ)
    (hu : ∀ y : S, X.ord (f : X.functionField) y.1 = 0 →
      algebraMap (X.presheaf.stalk y.1) X.functionField (u y).val = f)
    (hv : ∀ y : S, X.ord (g : X.functionField) y.1 = 0 →
      algebraMap (X.presheaf.stalk y.1) X.functionField (v y).val = g) :
    let a := fun y : S => X.ord (f : X.functionField) y.1
    let b := fun y : S => X.ord (g : X.functionField) y.1
    let shared := fun y : S => a y ≠ 0 ∧ b y ≠ 0
    let J := {y : S // shared y}
    let V := fun y : J => cycleComponent X y.val.val
    let t := fun y : J => tameResidue X y.val.val (hS _ y.val.property) f g
    ∀ (j : ∀ y : J, V y ⟶ Z) [∀ y, IsClosedImmersion (j y)],
      (∀ y, j y ≫ i = cycleComponentι X y.val.val) →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (q : J → I)
        (W : I → Scheme.{0}) [∀ y, AlgebraicGeometry.IsIntegral (W y)]
        [∀ y, IsLocallyNoetherian (W y)]
        (e : ∀ y, W y ⟶ Y) [∀ y, IsClosedImmersion (e y)]
        (π : ∀ y, V y ⟶ W (q y)) [∀ y, IsFinite (π y)] [∀ y, IsDominant (π y)],
      (∀ y, π y ≫ e (q y) = j y ≫ p) →
      let N := fun y : J =>
        letI : Algebra (W (q y)).functionField (V y).functionField :=
          (π y).functionFieldMap.hom.toAlgebra
        Units.map (Algebra.norm (W (q y)).functionField :
          (V y).functionField →* (W (q y)).functionField) (t y)
      let r := fun l (y : {y // q y = l}) =>
        (show (W l).functionFieldˣ from y.property ▸ N y.val)
      let res := fun y : S => Units.map
        ((cycleComponentFunctionFieldEquiv y.1).toMonoidHom.comp (X.residue y.1).hom.toMonoidHom)
      let D := fun (z : Z) (y : S) (r : (cycleComponent X y.1).functionFieldˣ) =>
        haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
          LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
        AlgebraicCycle.map (cycleComponentι X y.1) height height (AlgebraicCycle.div r) (i z)
      ∀ x : Y, (∀ z : Z, p z = x → Order.coheight (i z) = 2) →
        let fibre := (p.finite_preimage_singleton x).toFinset
        (∑ y : S, if a y = 0 then b y *
          ∑ z ∈ fibre, D z y (res y (u y)) * (p.residueDegree z : ℤ) else 0) -
        (∑ y : S, if b y = 0 then a y *
          ∑ z ∈ fibre, D z y (res y (v y)) * (p.residueDegree z : ℤ) else 0) =
        ∑ l, (AlgebraicCycle.map (e l) height height
            (AlgebraicCycle.div (∏ y, r l y))) x := by
  intro a b shared J V t j hj hji I hI hdec q W hW hn e he π hfin hdom hπ N r res D x hx fibre
  have eq := kresch_grouped_axis k i p f g S hS hsupp u v hu hv j hji q W e π hπ x hx
  rw [finsum_mem_eq_finite_toFinset_sum _ (p.finite_preimage_singleton x),
    Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply] at eq
  refine Eq.trans ?_ eq
  have exchange (a b : S → ℤ) (d : Z → S → ℤ) :
      (∑ y : S, if a y = 0 then b y *
        ∑ z ∈ fibre, d z y * (p.residueDegree z : ℤ) else 0) =
      ∑ z ∈ fibre, (∑ y : S, if a y = 0 then b y * d z y else 0) *
        (AlgebraicCycle.mapCoeff p height height z : ℤ) := by
    simp only [AlgebraicCycle.mapCoeff_height_eq_residueDegree k p, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : a y = 0 <;> simp [h, Finset.mul_sum, mul_assoc]
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (exchange a b (fun z y => D z y (res y (u y))))
    (exchange b a (fun z y => D z y (res y (v y))))

end HodgeAtoms.Stack
