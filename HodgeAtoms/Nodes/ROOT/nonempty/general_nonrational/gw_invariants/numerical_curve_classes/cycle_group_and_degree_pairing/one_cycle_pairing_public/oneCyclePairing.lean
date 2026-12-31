module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import Other.AlgebraicGeometry.Cycle.Component.GenericPoint
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.curveEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing


/-- The additive pairing of an invertible sheaf with one-cycles, obtained by extending the
Euler-characteristic degree of its restriction to each integral curve basis element. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing"]
noncomputable def oneCyclePairing
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V) :
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V →+ ℤ := by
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


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
