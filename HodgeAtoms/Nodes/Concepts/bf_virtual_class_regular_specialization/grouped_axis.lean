module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.kresch_boundary
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.norm_symbol
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.grouped_norm
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms

/-- At a point whose lifts have codimension two, the difference of the
two axis contributions pushed with residue degrees is the coefficient of
the principal cycles of the grouped norms on the common images. -/
theorem kresch_grouped_axis (k : Type) [Field k] {X Z Y : Scheme.{0}}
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
        (∑ᶠ z ∈ p ⁻¹' {x},
          ((∑ y : S, if a y = 0 then b y * D z y (res y (u y)) else 0) -
           (∑ y : S, if b y = 0 then a y * D z y (res y (v y)) else 0)) *
              (AlgebraicCycle.mapCoeff p height height z : ℤ)) =
          (∑ l, AlgebraicCycle.map (e l) height height
            (AlgebraicCycle.div (∏ y, r l y))) x := by
  intro a b shared J V t j hj hji I hI hdec q W hW hn e he π hfin hdom hπ N r res D x hx
  obtain ⟨axes, pushed⟩ := kresch_boundary_norm k i p f g S hS hsupp u v hu hv j hji
    (fun y => W (q y)) (fun y => e (q y)) π hπ
  have grouped := regularSpecialization_groupedDivisor q W e N
  refine Eq.trans ?_ (congrArg (fun c : AlgebraicCycle Y ℤ => c x) (pushed.trans grouped))
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  exact finsum_mem_congr rfl fun z hz => congrArg (· * _) (axes z (hx z hz)).symm

end HodgeAtoms
