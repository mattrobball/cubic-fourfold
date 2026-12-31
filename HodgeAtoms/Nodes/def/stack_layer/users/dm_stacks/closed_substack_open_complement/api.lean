module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A field-valued object outside a closed substack belongs to the complementary open. -/
@[blueprint "closed_substack_open_complement_field_point"]
theorem ClosedSubstack.openComplement_fieldPoint {B : Scheme.{u}} (X : StackOver B)
    (Z : ClosedSubstack X.X) (a : StackFieldPoint X.X.toSchPseudofunctor)
    (ha : ¬ Z.objects.prop ⟨op a.S⟩ a.x) :
    ∃ u : (Z.openComplement X).1.X.toSchPseudofunctor.obj ⟨op a.S⟩,
      ((Z.openComplement X).2.left.app ⟨op a.S⟩).toFunctor.obj u = a.x := by
  have hu : (Z.openComplementObjects X.X).prop ⟨op a.S⟩ a.x := by
    intro K inst f hf
    have hK : IsSpecOfField (Spec (.of K)) :=
      ⟨CommRingCat.of K, Field.toIsField _, ⟨Iso.refl _⟩⟩
    refine ha (Z.mem_of_points_eq a ⟨Spec (.of K), hK,
      (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a.x⟩ ?_ hf)
    refine Quot.sound ⟨Spec (.of K), hK, f, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
      (.mk (op (Spec (.of K)))))).symm.app _
  exact ⟨⟨a.x, hu⟩, rfl⟩

end HodgeAtoms.Stack
