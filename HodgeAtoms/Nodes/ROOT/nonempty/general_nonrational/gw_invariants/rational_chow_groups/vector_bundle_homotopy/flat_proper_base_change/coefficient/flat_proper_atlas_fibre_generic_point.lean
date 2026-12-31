module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_map_dim_eq_closure_univ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_point_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Points of a representing scheme for the generic fibre map to the
generic point of the source stack: a point of the fibre gives a field point
of `W` over the generic point of `V`, and properness (the map on point
spaces is closed) with equal dimensions forces that point to be generic in
`W`, as in the scheme lemma that a closed map of integral schemes of equal
dimension sends only the generic point to the generic point. Step of
`flat_proper_atlas_generic_fibre_zero_dim`. -/
@[blueprint "flat_proper_atlas_fibre_generic_point"]
theorem flatProperAtlasFibreGenericPoint {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdim : W.dimension = V.dimension)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space) (h : T ⟶ U)
    (hh : yoneda.map h = e.hom ≫ R.toSource) :
    ∀ t : T, closure {StackPoints.ofScheme aU (h t)} = Set.univ := by
  intro t
  have hVprops := closedSubstack_inherits_stack_properties X V
  have hQS : QuasiSober (StackPoints V.W.toStack) :=
    stackPoints_quasiSober (V.W.toStackOver X) hVprops
  have hT0 : T0Space (StackPoints V.W.toStack) :=
    ⟨fun x y hxy => rationalCycleBasisT0 (V.W.toStackOver X) hVprops y x
      (inseparable_iff_closure_eq.mp hxy)⟩
  obtain ⟨d, hdW⟩ := integralClosedSubstack_dimension_eq_natCast W
  have hdimX : topologicalKrullDim (StackPoints W.W.toStack) = (d : WithBot ℕ∞) := by
    have h := integralClosedSubstack_points_dimension S W
    rw [hdW] at h
    exact h
  have hdimY : topologicalKrullDim (StackPoints V.W.toStack) = (d : WithBot ℕ∞) := by
    have h := integralClosedSubstack_points_dimension X V
    rw [← hdim, hdW] at h
    exact h
  have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap q.left) := by
    obtain ⟨f, hfcont, hf⟩ := stackPoints_map_continuous q.left
    have hfeq : f = stackPointsMap q.left := by
      funext y
      induction y using Quot.ind with
      | _ a => exact (hf a).trans (stackPointsMap_mk q.left a.S a.isSpecOfField a.x).symm
    rwa [hfeq] at hfcont
  exact closure_eq_univ_of_isClosedMap_of_dim_eq (X := StackPoints W.W.toStack)
    (Y := StackPoints V.W.toStack) (f := stackPointsMap q.left)
    (x := StackPoints.ofScheme aU (h t))
    (η := StackPoints.ofScheme rV (IsLocalRing.closedPoint F)) W.irreducible hQS hT0 hcont
    (isClosedMap_stackPointsMap_of_isProper (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q hq) hdimX hdimY hgen
    (flatProperAtlasFibrePointImage q.left F rV U aU R T e h hh t)

end HodgeAtoms.Stack
