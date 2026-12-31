module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_length
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_chart_generic_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import TauCeti.Topology.KrullDimension.Basic

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open IntegralSubstack

/-- A point and its image in a separated finite type DM stack have
the same dimension on any representable étale chart. -/
theorem regularSpecialization_chartHeight {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    {U : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (s : U ⟶ Spec (.of K)) [LocallyOfFiniteType s] (x : U) :
    @height _ (specializationPreorder (StackPoints X.X)) (StackPoints.ofScheme t x) =
      height x := by
  let ξ := StackPoints.ofScheme t x
  have hex := fun (T : Set (StackPoints X.X)) (h : IsClosed T) (h₁ : IsIrreducible T) =>
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX T h h₁
  obtain ⟨W, hW⟩ := hex (closure {ξ}) isClosed_closure isIrreducible_singleton.closure
  have hr : closure {ξ} = Set.range W.W.pointsMap := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨S, hS, a⟩, rfl⟩ := Quot.exists_rep y
      exact ⟨Quot.mk _ ⟨S, hS, ⟨a, (hW ⟨S, hS, a⟩).2 hy⟩⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨⟨S, hS, a⟩, rfl⟩ := Quot.exists_rep y
      exact (hW ⟨S, hS, a.obj⟩).1 a.property
  obtain ⟨A, u, he, hs⟩ := W.etaleAtlas_exists
  obtain ⟨d, hd⟩ := integralClosedSubstack_dimension_eq_natCast W
  obtain ⟨m, hm, hmd⟩ := (pointHeight_iff_substackDimension X hX d ξ).mpr
    ⟨W, A, u, by simpa using hd, he, hs,
      hr.trans (cartier_range_ofScheme_atlas X W.W u he hs).symm⟩
  obtain ⟨Z, i, v, hi, sq⟩ := closedSubstackInverseImageSchemeRep (X := X) W.W U t
  have hv := isRepresentableWith_fst_of_isTwoCartesian sq ht
  have hξ : ξ ∈ closure {ξ} := subset_closure rfl
  rw [hr] at hξ
  obtain ⟨y, hy⟩ := hξ
  let e := Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor
  have h := (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _
    (isTwoCartesian_swap sq) (StackPoints.ofScheme e x)).mp
  have hmem := h ⟨y, by
    exact (congrFun (ClosedSubstack.stackPointsMap_inclusionOver X W.W) y).trans
      (hy.trans (stackPointsMap_ofScheme_comp e t x).symm)⟩
  rw [range_stackPointsMap_schemeStackMap] at hmem
  obtain ⟨w, ⟨z, rfl⟩, hw⟩ := hmem
  have hz : i z = x := (isHomeomorph_stackPointsOfScheme_id U).injective hw
  have heq : W.W.pointsMap (StackPoints.ofScheme v z) = ξ := by
    obtain ⟨a, b, c, d'⟩ := sq
    have hcomm := (TwoCartesianSquareAt.mk a b c d').comm
    rw [← ClosedSubstack.stackPointsMap_inclusionOver X W.W]
    refine (stackPointsMap_ofScheme_comp v _ z).trans ?_
    exact (StackPoints.ofScheme_eq_of_modification (T := Z) (Y := X.X)
      (f := v.vcomp (W.W.inclusionOver X).left) (g := (schemeStackMap i).vcomp t)
      hcomm.hom.as z).trans ((StackPoints.ofScheme_precomp t i z).trans
        (congrArg (StackPoints.ofScheme t) hz))
  have hg : IsGenericPoint (StackPoints.ofScheme v z) Set.univ := by
    apply isGenericPoint_iff_specializes.mpr
    intro a
    refine iff_of_true ?_ trivial
    have emb : Topology.IsEmbedding (show StackPoints W.W.toStack → StackPoints X.X from
      W.W.pointsMap) := W.W.pointsMap_embedding
    apply emb.isInducing.specializes_iff.mp
    rw [heq]
    have ha : W.W.pointsMap a ∈ closure ({ξ} : Set (StackPoints X.X)) := by
      rw [hr]
      exact Set.mem_range_self a
    exact specializes_iff_mem_closure.mpr ha
  have hdim := (etaleChart_generic_height K W Z v (i ≫ s) hv inferInstance z hg).trans hd
  have hz' : height z = d := by exact_mod_cast hdim
  have hzx : height x = height z := hz ▸ i.isClosedEmbedding.height_apply_eq_height z
  exact hm.trans (by rw [hzx, hz', show m = d by omega])

end HodgeAtoms.Stack
