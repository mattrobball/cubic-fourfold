module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A point of the space representing a 2-fibre product transports to any other representation
of the same 2-fibre product, without changing its image in the test scheme. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_point_transport"]
theorem spaceRep_point_transport {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R R' : SpaceRep f t) (y : Points R.space) :
    ∃ y' : Points R'.space, Points.map R'.toBase y' = Points.map R.toBase y := by
  induction y using Points.ind with
  | mk a =>
    obtain ⟨S, hS, x⟩ := a
    refine ⟨Points.mk ⟨S, hS, R'.pointOf (R.objOf x)⟩, ?_⟩
    rw [Points.map_mk, Points.map_mk]
    have key : R'.toBase.app (op S) (R'.pointOf (R.objOf x)) =
        R.toBase.app (op S) x := by
      rw [R'.toBase_app, R.toBase_app]
      have hcounit : R'.objOf (R'.pointOf (R.objOf x)) ≅ R.objOf x := by
        have hInst := R'.isEquivalence (op S)
        exact eqToIso (by rfl) ≪≫ (R'.equiv (op S)).asEquivalence.counitIso.app (R.objOf x)
      exact Pseudofunctor.ofPresheaf.eq_of_hom hcounit.hom.snd
    rw [key]

end HodgeAtoms.Stack
