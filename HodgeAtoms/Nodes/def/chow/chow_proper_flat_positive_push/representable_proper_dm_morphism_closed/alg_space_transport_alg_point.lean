module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The stack point of `|ofAlgSpace A|` underlying a point of `|A|`. -/
@[blueprint "HodgeAtoms.Stack.algSpaceToStackPoint"]
noncomputable def algSpaceToStackPoint (A : AlgSpace.{u}) :
    Points A.obj → dmFiniteTypeProperStacks.points (ofAlgSpace A) :=
  fun p => Points.lift (fun a =>
    (Quot.mk _
      (⟨a.S, a.isSpecOfField, (⟨⟨a.x⟩⟩ : ULift.{u + 1} (Discrete (A.obj.obj (op a.S))))⟩ :
      StackFieldPoint (ofAlgSpace A).toSchPseudofunctor) :
      dmFiniteTypeProperStacks.points (ofAlgSpace A))) (by
    intro a b h
    obtain ⟨L, hL, i, j, hx⟩ := h
    have e : ((ofAlgSpace A).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
        (⟨⟨a.x⟩⟩ : ULift.{u + 1} (Discrete (A.obj.obj (op a.S)))) ≅
        ((ofAlgSpace A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
          (⟨⟨b.x⟩⟩ : ULift.{u + 1} (Discrete (A.obj.obj (op b.S)))) :=
      eqToIso (ULift.ext (Discrete.ext (by
        change (A.obj.map i.op) a.x = (A.obj.map j.op) b.x
        exact hx)))
    exact Quot.sound ⟨L, hL, i, j, ⟨e⟩⟩) p



end HodgeAtoms.Stack
