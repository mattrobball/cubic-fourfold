module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.kresch_boundary
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms

universe u

/-- Kresch's common-branch cycle on the closed locus, together with the
actual functions on its finite images. Repeated images are allowed. -/
theorem kresch_boundary_norm (k : Type u) [Field k] {X Z Y : Scheme.{u}}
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
      ∀ (W : J → Scheme.{u}) [∀ y, AlgebraicGeometry.IsIntegral (W y)]
        [∀ y, IsLocallyNoetherian (W y)]
        (e : ∀ y, W y ⟶ Y) [∀ y, IsClosedImmersion (e y)]
        (π : ∀ y, V y ⟶ W y) [∀ y, IsFinite (π y)] [∀ y, IsDominant (π y)],
      (∀ y, π y ≫ e y = j y ≫ p) →
      let A := fun y : J =>
        haveI : IsLocallyNoetherian (V y) :=
          LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val.val)
        AlgebraicCycle.map (j y) height height (AlgebraicCycle.div (t y))
      let B := fun y : J =>
        letI : Algebra (W y).functionField (V y).functionField :=
          (π y).functionFieldMap.hom.toAlgebra
        let r := Units.map (Algebra.norm (W y).functionField :
          (V y).functionField →* (W y).functionField) (t y)
        AlgebraicCycle.map (e y) height height (AlgebraicCycle.div r)
      (∀ z : Z, Order.coheight (i z) = 2 →
        let res := fun y : S => Units.map
          ((cycleComponentFunctionFieldEquiv y.1).toMonoidHom.comp (X.residue y.1).hom.toMonoidHom)
        let D := fun (y : S) (r : (cycleComponent X y.1).functionFieldˣ) =>
          haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
            LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
          AlgebraicCycle.map (cycleComponentι X y.1) height height (AlgebraicCycle.div r) (i z)
        (∑ y : J, A y) z =
          (∑ y : S, if a y = 0 then b y * D y (res y (u y)) else 0) -
          (∑ y : S, if b y = 0 then a y * D y (res y (v y)) else 0)) ∧
      AlgebraicCycle.map p height height (∑ y : J, A y) = ∑ y : J, B y := by
  classical
  intro a b shared J V t j hj hji W hW hn e he π hfin hdom hπ A B
  constructor
  · intro z hz res D
    have hc := kresch_boundary_coefficient k (i z) hz f g S hS (fun y _ => hsupp y) u v hu hv
    refine Eq.trans ?_ hc.symm
    let w := fun y : S => if shared y then D y (tameResidue X y.val (hS _ y.property) f g) else 0
    change (∑ y : J, A y) z = ∑ y : S, w y
    rw [← Fintype.sum_subtype_add_sum_subtype shared w]
    have hz' : (∑ y : {y : S // ¬ shared y}, w y.val) = 0 :=
      Finset.sum_eq_zero fun y _ => ite_eq_right y.property
    rw [hz', add_zero, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hnV : IsLocallyNoetherian (V y) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val.val)
    refine Eq.trans ?_ (ite_eq_left y.property : w y.val = D y.val (t y)).symm
    change AlgebraicCycle.map (j y) height height (AlgebraicCycle.div (t y)) z = _
    rw [← AlgebraicCycle.map_height_apply_of_isClosedImmersion i,
      ← AlgebraicCycle.map_height_comp_of_isClosedImmersion]
    have hmap : ∀ (l m : V y ⟶ X) [QuasiCompact l] [QuasiCompact m], l = m →
        AlgebraicCycle.map l height height (AlgebraicCycle.div (t y)) =
          AlgebraicCycle.map m height height (AlgebraicCycle.div (t y)) := by
      rintro l m _ _ rfl
      rfl
    exact congrArg (fun c : AlgebraicCycle X ℤ => c (i z)) (hmap _ _ (hji y))
  · let P : AlgebraicCycle Z ℤ →+ AlgebraicCycle Y ℤ :=
      AddMonoidHom.mk' (AlgebraicCycle.map p height height)
        (AlgebraicCycle.map_add p height height)
    change P (∑ y : J, A y) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    let : (V y).Over (Spec (.of k)) := ⟨j y ≫ Z ↘ Spec (.of k)⟩
    let : (W y).Over (Spec (.of k)) := ⟨e y ≫ Y ↘ Spec (.of k)⟩
    have : (e y).IsOver (Spec (.of k)) := ⟨rfl⟩
    have : (π y).IsOver (Spec (.of k)) := ⟨by
      change π y ≫ e y ≫ Y ↘ Spec (.of k) = j y ≫ Z ↘ Spec (.of k)
      rw [← Category.assoc, hπ, Category.assoc, comp_over p]⟩
    have : LocallyOfFiniteType (V y ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (j y ≫ Z ↘ Spec (.of k)))
    have : LocallyOfFiniteType (W y ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (e y ≫ Y ↘ Spec (.of k)))
    have : IsLocallyNoetherian (V y) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val.val)
    have hd := Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isDominant (π y)
    have hnorm := HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm k (π y) hd (t y)
    have hmap : ∀ (l m : V y ⟶ Y) [QuasiCompact l] [QuasiCompact m], l = m →
        AlgebraicCycle.map l height height (AlgebraicCycle.div (t y)) =
          AlgebraicCycle.map m height height (AlgebraicCycle.div (t y)) := by
      rintro l m _ _ rfl
      rfl
    refine (AlgebraicCycle.map_height_comp_of_isClosedImmersion (j y) p
      (AlgebraicCycle.div (t y))).symm.trans ?_
    refine (hmap _ _ (hπ y).symm).trans ?_
    refine (AlgebraicCycle.map_height_comp k (π y) (e y) (AlgebraicCycle.div (t y))).trans ?_
    exact congrArg (AlgebraicCycle.map (e y) height height) hnorm

end HodgeAtoms
