module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The map on stack points induced by a morphism of stacks in groupoids, sending a field-valued
point represented by `(S, x)` to the point represented by `(S, φ_S(x))`. -/
@[blueprint "def.stack_layer.stack_points_map"]
noncomputable def stackPointsMap {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) :
    dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y := by
  change StackPoints X → StackPoints Y
  exact Quot.map (fun a => ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩) (by
    rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
    refine ⟨L, hL, i, j, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).symm.app a.x ≪≫
      (φ.app ⟨op L⟩).toFunctor.mapIso e ≪≫
      (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app b.x)

/-- Computation equation for `stackPointsMap`: the map on stack points sends the class of each
field-valued point to the class of its image. This is the defining clause of `stackPointsMap`,
recorded beside the definition for use in proofs. -/
theorem stackPointsMap_mk {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (S : Scheme.{u}) (hS : IsSpecOfField S)
    (x : X.toSchPseudofunctor.obj (.mk (op S))) :
    stackPointsMap φ (Quot.mk _ ⟨S, hS, x⟩ : StackPoints X) =
      Quot.mk _ ⟨S, hS, (φ.app (.mk (op S))).toFunctor.obj x⟩ := by
  rfl

/-- The map on point spaces induced by the identity morphism of a stack in groupoids is the
identity map on that point space: it leaves the class of every field-valued point unchanged. -/
@[blueprint "def.stack_layer.stack_points_map.map_mk"]
theorem stackPointsMap_id (X : StackInGroupoids.{u}) :
    stackPointsMap (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) =
      (id : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points X) := by
  funext q
  induction q using Quot.ind with
  | mk a =>
    obtain ⟨S, hS, x⟩ := a
    rw [stackPointsMap_mk]
    rfl

end HodgeAtoms.Stack
