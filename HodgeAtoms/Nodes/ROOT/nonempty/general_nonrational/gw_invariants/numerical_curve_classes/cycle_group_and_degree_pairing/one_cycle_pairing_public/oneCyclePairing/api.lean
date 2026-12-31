module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import Other.AlgebraicGeometry.Cycle.Component.GenericPoint
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing



/-- There is a unique additive homomorphism on one-cycles whose value on every curve basis
cycle is the Euler-characteristic degree of the restricted invertible sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.basis_and_uniqueness"]
theorem oneCyclePairing_basis_and_unique
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V) :
    letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
    let ι := {x : V // Order.height x = 1}
    let rep : ∀ x : ι,
        ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of k))) (_ : C.IsCurveOver k) (i : C ⟶ V),
          IsClosedImmersion i ∧ i ≫ f = (C ↘ Spec (.of k)) ∧
            i.base (genericPoint C) = x.1 :=
      fun x => exists_integral_curve_representative f x.1 x.2
    let degree : ι → ℤ := fun x => by
      let C : Scheme.{u} := Classical.choose (rep x)
      letI : C.Over (Spec (.of k)) := Classical.choose (Classical.choose_spec (rep x))
      let i : C ⟶ V := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (rep x))))
      exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)
    (∀ x : ι, oneCyclePairing f L
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single x 1)) = degree x) ∧
    ∀ φ : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V →+ ℤ,
      (∀ x : ι, φ
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single x 1)) = degree x) → φ = oneCyclePairing f L := by
  classical
  letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
  let ι := {x : V // Order.height x = 1}
  let rep : ∀ x : ι,
      ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of k))) (_ : C.IsCurveOver k) (i : C ⟶ V),
        IsClosedImmersion i ∧ i ≫ f = (C ↘ Spec (.of k)) ∧
          i.base (genericPoint C) = x.1 :=
    fun x => exists_integral_curve_representative f x.1 x.2
  let degree : ι → ℤ := fun x => by
    let C : Scheme.{u} := Classical.choose (rep x)
    letI : C.Over (Spec (.of k)) := Classical.choose (Classical.choose_spec (rep x))
    let i : C ⟶ V := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep x))))
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)
  let curveToFree : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V →+ FreeAddCommGroup ι :=
    { toFun := fun z => Finsupp.toFreeAddCommGroup
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V) z)
      map_zero' := by simp
      map_add' := by intro z w; simp }
  let freeToCurve : FreeAddCommGroup ι →+
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V :=
    { toFun := fun z =>
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (FreeAddCommGroup.toFinsupp z)
      map_zero' := by simp
      map_add' := by intro z w; simp }
  let extend : FreeAddCommGroup ι →+ ℤ := FreeAddCommGroup.lift degree
  refine ⟨?_, ?_⟩
  · intro x
    simp [oneCyclePairing, FreeAddCommGroup.lift_apply_of]
  · intro φ hφ
    apply AddMonoidHom.ext
    intro z
    have hgen : ∀ x, (φ.comp freeToCurve) (FreeAddCommGroup.of x) = degree x := by
      intro x
      simpa [freeToCurve, degree] using hφ x
    calc
      φ z = (φ.comp freeToCurve) (curveToFree z) := by
        simp [freeToCurve, curveToFree]
      _ = extend (curveToFree z) :=
        FreeAddCommGroup.lift_unique degree (φ.comp freeToCurve) hgen
      _ = oneCyclePairing f L z := by
        rfl

/-- Unfolding equation for `oneCyclePairing`: it is the free extension of the
Euler-characteristic degrees on integral curve representatives, composed with the
identification of one-cycles with the free group on height-one points. -/
theorem oneCyclePairing_eq
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V) :
    oneCyclePairing f L = by
    classical
    letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
    let ι := {x : V // Order.height x = 1}
    let rep : ∀ x : ι,
        ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of k))) (_ : C.IsCurveOver k) (i : C ⟶ V),
          IsClosedImmersion i ∧ i ≫ f = (C ↘ Spec (.of k)) ∧
            i.base (genericPoint C) = x.1 :=
      fun x => exists_integral_curve_representative f x.1 x.2
    let degree : ι → ℤ := fun x => by
      let C : Scheme.{u} := Classical.choose (rep x)
      letI : C.Over (Spec (.of k)) := Classical.choose (Classical.choose_spec (rep x))
      let i : C ⟶ V := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (rep x))))
      exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)
    let extend : FreeAddCommGroup ι →+ ℤ := FreeAddCommGroup.lift degree
    let curveToFree : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V →+ FreeAddCommGroup ι :=
      { toFun := fun z => Finsupp.toFreeAddCommGroup
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V) z)
        map_zero' := by simp
        map_add' := by intro z w; simp }
    exact extend.comp curveToFree
:= by
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
