module


public meta import HodgeAtoms.Blueprint.Attr
meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On a spectrum of a field, membership in a closed substack follows from membership of its
unique underlying stack point in the image of the closed substack's point map. -/
@[blueprint "stack_closed_substack_mem_of_reduced_points.field_case"]
theorem ClosedSubstack.mem_of_isSpecOfField_of_points {Y : StackInGroupoids.{u}}
    (V : ClosedSubstack Y) {S : Scheme.{u}} (hS : IsSpecOfField S)
    (x : Y.toSchPseudofunctor.obj (.mk (op S))) (s : S)
    (h : StackPoints.ofObj x s ∈ Set.range V.pointsMap) :
    V.objects.prop (.mk (op S)) x := by
  have hpt : StackPoints.ofObj x s =
      (Quot.mk _ ⟨S, hS, x⟩ : StackPoints Y) := by
    unfold StackPoints.ofObj
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId
      (.mk (op (Spec (S.residueField s)))))).app
        ((Y.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj x)
  rw [hpt] at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨z, rfl⟩ := Quot.exists_rep z
  let b : StackFieldPoint V.toStack.toSchPseudofunctor := ⟨z.S, z.isSpecOfField, z.x⟩
  let bY : StackFieldPoint Y.toSchPseudofunctor := ⟨b.S, b.isSpecOfField, b.x.obj⟩
  have hb : V.objects.prop ⟨op b.S⟩ b.x.obj := b.x.property
  have hab : (Quot.mk _ ⟨S, hS, x⟩ : StackPoints Y) =
      (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩ : StackPoints Y) := by
    have hmap : V.pointsMap (Quot.mk _ z) =
        (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩ : StackPoints Y) := by
      rfl
    exact hz.symm.trans hmap
  exact ClosedSubstack.mem_of_points_eq V ⟨S, hS, x⟩ bY hab hb

end HodgeAtoms.Stack
