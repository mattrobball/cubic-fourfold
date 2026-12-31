module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists

public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.zero.nonsep.api
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import TauCeti.Topology.Connected.Basic

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

set_option backward.isDefEq.respectTransparency false in
/-- Split a matching tower by the ambient connected component of its glued point.
The resulting open and closed pieces recover every Chow class by restriction and pushforward. -/
theorem bigJFixed_component_split {N : StackOver (Spec (.of ℂ))} (hN : IsSeparatedDMFiniteType N)
    {R : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N.X R)
    [Fintype (ConnectedComponents (StackPoints R))] :
    let C := ConnectedComponents (StackPoints R)
    ∃ (W : C → ClosedSubstack N.X)
      (hW : ∀ c, IsSeparatedDMFiniteType ((W c).toStackOver N))
      (ho : ∀ c, representableOpenImmersion N.X.toSchPseudofunctor
        ((W c).toStackOver N).X.toSchPseudofunctor ((W c).inclusionOver N).left)
      (hp : ∀ c, IsProperMorphismDMStacks (hW c) hN ((W c).inclusionOver N)),
      (∀ c (T : Scheme.{0}) (x : N.X.toSchPseudofunctor.obj ⟨op T⟩),
        (W c).objects.prop ⟨op T⟩ x ↔
          ∀ t : T, ConnectedComponents.mk (show StackPoints R from stackPointsMap π (StackPoints.ofObj x t)) = c) ∧
      ∀ (k : ℤ) (x : rationalChowGroup N.X k),
        (∑ c, chowProperPushforward ℂ k (hW c) hN ((W c).inclusionOver N) (hp c)
          (openChowRestriction (hW c) hN ((W c).inclusionOver N) (ho c) k x)) = x := by
  classical
  intro C
  let tag := fun (x : StackPoints N.X) => ConnectedComponents.mk (show StackPoints R from stackPointsMap π x)
  have aux (c : C) :
      ∃ W : ClosedSubstack N.X, representableOpenImmersion N.X.toSchPseudofunctor
        (W.toStackOver N).X.toSchPseudofunctor (W.inclusionOver N).left ∧
        (∀ (T : Scheme.{0}) (x : N.X.toSchPseudofunctor.obj ⟨op T⟩),
          W.objects.prop ⟨op T⟩ x ↔ ∀ t : T, tag (StackPoints.ofObj x t) = c) ∧
        ∀ x, x ∈ Set.range (points_map_continuous (W.inclusionOver N).left).choose ↔ tag x = c := by
    let Z := {x : StackPoints N.X | tag x = c}
    have hZ : IsClopen Z := by
      obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
      have eq : Z =  (show StackPoints N.X → StackPoints R from stackPointsMap π) ⁻¹' connectedComponent x := by
        ext y
        change ConnectedComponents.mk (show StackPoints R from stackPointsMap π y) = c ↔ stackPointsMap π y ∈ connectedComponent x
        rw [← hx]
        exact ConnectedComponents.coe_eq_coe'
      rw [eq]
      refine IsClopen.preimage ?_ (stackPointsMap_continuous π)
      exact ⟨isClosed_connectedComponent,
        Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite x⟩
    let P : N.X.toSchPseudofunctor.ObjectProperty :=
      { prop := fun T x => ∀ t : T.as.unop, StackPoints.ofObj (T := T.as.unop) x t ∈ Z }
    have hiso : P.IsClosedUnderIsomorphisms :=
      ⟨fun T => ⟨fun e hx t => (ofObj_eq_of_iso (T := T.as.unop) e t) ▸ hx t⟩⟩
    have hmap : P.IsClosedUnderMapObj :=
      ⟨fun {_ _ x} hx f t => by
        have h := ofObj_map (X := N.X) f.as.unop x t
        exact h.symm ▸ hx (f.as.unop t)⟩
    obtain ⟨hs, hc, ho⟩ := exists_isStack_isClosedImmersion_of_clopen_loci P (fun T x => by
      have hcont : @Continuous T (StackPoints N.X) _ (StackPoints.instTopologicalSpace N.X) (StackPoints.ofObj x) :=
        ofObj_continuous (X := N.X) x
      refine ⟨⟨_, hZ.isOpen.preimage hcont⟩, hZ.isClosed.preimage hcont, fun V g => ?_⟩
      exact forall_congr' fun v => by
        rw [show StackPoints.ofObj ((N.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) v =
          StackPoints.ofObj x (g v) from ofObj_map g x v]
        rfl)
    let W : ClosedSubstack N.X := ⟨P, hiso, hmap, hs, hc⟩
    refine ⟨W, ho, fun _ _ => Iff.rfl, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      induction y using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, y⟩ := a
        refine (congrArg tag (pointsMap_mk (W.inclusionOver N).left S hS y)).trans ?_
        obtain ⟨t⟩ := (isSpecOfField_subsingleton hS).2
        exact (congrArg tag (StackPoints.ofObj_eq_mk hS y.obj t)).symm.trans (y.property t)
    · induction x using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, x⟩ := a
        intro hx
        have h : P.prop ⟨op S⟩ x := fun t => (StackPoints.ofObj_eq_mk hS x t).symm ▸ hx
        exact ⟨StackPoints.mk ⟨S, hS, ⟨x,h⟩⟩, pointsMap_mk (W.inclusionOver N).left S hS ⟨x,h⟩⟩
  choose W ho hm hr using aux
  let hW := fun c => isSeparatedDMFiniteType_closedSubstack N hN (W c)
  let hp := fun c => closedSubstack_inclusionOver_isProper hN (W c) (hW c)
  refine ⟨W, hW, ho, hp, hm, ?_⟩
  intro k x
  let e := (Fintype.equivFin C).symm
  let part : ConePresentationPartition N (Fin (Fintype.card C)) :=
    { piece := fun i => W (e i)
      isOpen := fun i => ho (e i)
      disjoint := fun i j hij => Set.disjoint_left.mpr fun y hi hj =>
        hij (e.injective (((hr (e i) y).mp hi).symm.trans ((hr (e j) y).mp hj)))
      covers := Set.eq_univ_of_forall fun y => by
        obtain ⟨i, hi⟩ := e.surjective (tag y)
        exact Set.mem_iUnion.mpr ⟨i, (hr (e i) y).mpr hi.symm⟩ }
  rw [← Equiv.sum_comp e]
  exact (rationalChow_eq_sum_partition hN part (fun i => hW (e i)) (fun i => hp (e i)) k x).symm

end HodgeAtoms
