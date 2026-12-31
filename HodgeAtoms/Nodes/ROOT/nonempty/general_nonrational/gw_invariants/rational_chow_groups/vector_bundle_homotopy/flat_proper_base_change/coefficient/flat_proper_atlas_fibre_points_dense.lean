module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_point_image
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `q : W ⟶ V` be a morphism of stacks in groupoids and `rV` a field-valued
point of `V` whose image point is dense. If the scheme representing the fibre of
`aU ≫ q` over `rV` has a point, then the image of `q` on field points is dense: that
point maps to the image of `rV`. Step of
`flat_proper_atlas_fibre_generators_algebraic`. -/
@[blueprint "flat_proper_atlas_fibre_points_dense"]
theorem flatProperAtlasFibrePointsDense {W V : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom W V)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W)
    (R : SpaceRep (aU.vcomp q) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space) (h : T ⟶ U)
    (hh : yoneda.map h = e.hom ≫ R.toSource)
    (t : T) :
    @Dense (dmFiniteTypeProperStacks.points V)
      (dmFiniteTypeProperStacks.pointsTopology V)
      {y | ∃ a : StackFieldPoint W.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (q.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints V))} := by
  have himg := flatProperAtlasFibrePointImage q F rV U aU R T e h hh t
  have hη : StackPoints.ofScheme rV (IsLocalRing.closedPoint F) ∈
      {y | ∃ a : StackFieldPoint W.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (q.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints V))} := by
    refine ⟨⟨Spec (U.residueField (h t)),
      ⟨U.residueField (h t), Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (W.toSchPseudofunctor.map (U.fromSpecResidueField (h t)).op.toLoc).toFunctor.obj
        ((aU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩, ?_⟩
    have e1 : (Quot.mk _ ⟨Spec (U.residueField (h t)),
        ⟨U.residueField (h t), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (W.toSchPseudofunctor.map (U.fromSpecResidueField (h t)).op.toLoc).toFunctor.obj
          ((aU.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩ :
        StackPoints W) = StackPoints.ofScheme aU (h t) := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    exact himg.symm.trans ((congrArg (stackPointsMap q) e1).symm.trans
      (stackPointsMap_mk q _ _ _))
  intro x
  have hsub := closure_mono (Set.singleton_subset_iff.mpr hη)
  exact hsub (hgen.ge (Set.mem_univ x))

end HodgeAtoms.Stack
