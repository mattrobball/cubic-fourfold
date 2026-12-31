module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_closed_substack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Cut a DM test stack by a closed condition on the image of its points.
The complementary open avoids the condition, including on non-closed points. -/
theorem exists_closedSubstack_cutting_point_map {B : Scheme.{u}} (X : StackOver B)
    (hX : IsSeparatedDMFiniteType X) {A : Type*} [TopologicalSpace A]
    (p : dmFiniteTypeProperStacks.points X.X → A)
    (hp : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X.X) _ p)
    (C : Set A) (hC : IsClosed C) :
    ∃ Z : ClosedSubstack X.X,
      (∀ x, p (stackPointsMap (Z.inclusionOver X).left x) ∈ C) ∧
      (∀ x, p (stackPointsMap (Z.openComplement X).2.left x) ∉ C) := by
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  obtain ⟨Z, hZ⟩ := exists_closedSubstack_of_isClosed X hX (p ⁻¹' C) (hC.preimage hp)
  refine ⟨Z, ?_, ?_⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨S, hS, x₀⟩
    refine (congrArg (fun y => p y ∈ C)
      (stackPointsMap_mk (X := (Z.toStackOver X).X) (Y := X.X)
        (Z.inclusionOver X).left S hS x₀)).mpr ?_
    let b : StackFieldPoint X.X.toSchPseudofunctor :=
      ⟨S, hS, ((Z.inclusionOver X).left.app ⟨op S⟩).toFunctor.obj x₀⟩
    exact (hZ b).mp x₀.2
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨S, hS, x₀⟩
    refine (congrArg (fun y => p y ∉ C)
      (stackPointsMap_mk (X := (Z.openComplement X).1.X) (Y := X.X)
        (Z.openComplement X).2.left S hS x₀)).mpr ?_
    intro hx
    let b : StackFieldPoint X.X.toSchPseudofunctor :=
      ⟨S, hS, ((Z.openComplement X).2.left.app ⟨op S⟩).toFunctor.obj x₀⟩
    have hb : Z.objects.prop ⟨op S⟩ b.x := (hZ b).mpr hx
    obtain ⟨R, hR, ⟨e⟩⟩ := hS
    let _ : Field R := hR.toField
    let g : Spec (CommRingCat.of R) ⟶ S := e.inv
    have hav : (Z.openComplementObjects X.X).prop ⟨op S⟩ b.x := x₀.2
    exact hav R g (Z.isClosedUnderMapObj.map_obj hb g.op.toLoc)

end HodgeAtoms.Stack
