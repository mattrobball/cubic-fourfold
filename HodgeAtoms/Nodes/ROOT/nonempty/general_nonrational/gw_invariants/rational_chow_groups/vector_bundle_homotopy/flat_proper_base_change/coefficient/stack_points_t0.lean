module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The point space of an integral closed substack of a separated finite-type
Deligne-Mumford stack over a field is T₀: inseparable points lift to an étale
atlas, where mutual generization lifts force equality by the atlas fibre
antichain lemma. Step of `cartesian_generic_fibre_dimension_eq`. -/
@[blueprint "integralClosedSubstack_points_t0"]
theorem integralClosedSubstack_points_t0Space {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : IntegralClosedSubstack X) :
    @T0Space (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have hW := closedSubstack_inherits_stack_properties X W
  obtain ⟨U, p, het, hsj⟩ := W.etaleAtlas_exists
  have hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p :=
    ⟨het.1, het.2.1, fun T t => by
      obtain ⟨R, hP⟩ := het.2.2 T t
      obtain ⟨π, hE⟩ := hP
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hE
      exact ⟨R, π, inferInstance⟩⟩
  let A : SmoothAtlas W.W.toStack.toSchPseudofunctor :=
    { U := U, map := p, isSmooth := hSmooth, isSurjective := hsj }
  have hsurjF : Function.Surjective
      (fun s => dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U p s) :=
    (points_atlas_and_space_agreement.2 A).2.2
  refine ⟨fun {x y} hxy => ?_⟩
  have hxy' : @Inseparable (StackPoints W.W.toStack)
      (StackPoints.instTopologicalSpace W.W.toStack) x y := hxy
  obtain ⟨u, hu⟩ := hsurjF x
  have hu' : StackPoints.ofScheme p u = x := hu
  obtain ⟨u', hu'sp, hu'eq⟩ := etaleChart_lift_generization (W.W.toStackOver X) hW p het u y (by
    have h : @Specializes (StackPoints W.W.toStack)
        (StackPoints.instTopologicalSpace W.W.toStack) y x := hxy'.symm.specializes
    rw [← hu'] at h
    exact h)
  obtain ⟨u'', hu''sp, hu''eq⟩ := etaleChart_lift_generization (W.W.toStackOver X) hW p het u' x (by
    have h : @Specializes (StackPoints W.W.toStack)
        (StackPoints.instTopologicalSpace W.W.toStack) x y := hxy'.specializes
    rw [← hu'eq] at h
    exact h)
  have hanti : u'' = u :=
    etaleAtlas_eq_of_specializes_of_map_eq (W.W.toStackOver X) hW p het u'' u
      (hu''sp.trans hu'sp) (hu''eq.trans hu'.symm)
  have hsp : u ⤳ u' := by
    rw [← hanti]
    exact hu''sp
  have hua : u' = u := (hu'sp.antisymm hsp).eq
  exact hu'.symm.trans ((congrArg (StackPoints.ofScheme p) hua).symm.trans hu'eq)

end HodgeAtoms.Stack
