module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map on point spaces induced by the inclusion of a closed substack is injective: if two
field points of the substack have the same class in the ambient stack, they are related over a
common field, and the comparison isomorphism in the ambient fibre lifts to the full subcategory. -/
@[blueprint "reduced_image.substack_points_map_injective"]
theorem ClosedSubstack.pointsMap_injective {Y : StackInGroupoids.{u}} (V : ClosedSubstack Y) :
    Function.Injective V.pointsMap := by
  let _ : (V.objects : Y.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    V.isClosedUnderMapObj
  rintro ⟨a⟩ ⟨b⟩ hab
  let rY := fun a b : StackFieldPoint Y.toSchPseudofunctor =>
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
      Nonempty ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
        (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)
  have key : ∀ c d, Relation.EqvGen rY c d → ∀ (hc : V.objects.prop ⟨op c.S⟩ c.x)
      (hd : V.objects.prop ⟨op d.S⟩ d.x),
      (show dmFiniteTypeProperStacks.points V.toStack from
        Quot.mk _ ⟨c.S, c.isSpecOfField, ⟨c.x, hc⟩⟩) = Quot.mk _ ⟨d.S, d.isSpecOfField, ⟨d.x, hd⟩⟩ := by
    intro c d h
    induction h with
    | rel c d h =>
      intro hc hd
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := h
      exact Quot.sound ⟨L, hL, i, j,
        ⟨(ObjectProperty.fullyFaithfulι (V.objects.prop ⟨op L⟩)).preimageIso e⟩⟩
    | refl c => intro _ _; rfl
    | symm c d _ ih => intro hc hd; exact (ih hd hc).symm
    | trans c m d h1 _ ih1 ih2 =>
      intro hc hd
      have hm : V.objects.prop ⟨op m.S⟩ m.x :=
        V.mem_of_points_eq ⟨m.S, m.isSpecOfField, m.x⟩ ⟨c.S, c.isSpecOfField, c.x⟩
          (Quot.eqvGen_sound h1).symm hc
      exact (ih1 hc hm).trans (ih2 hm hd)
  have h := Quot.eqvGen_exact hab
  exact key _ _ h a.x.property b.x.property

end HodgeAtoms.Stack
