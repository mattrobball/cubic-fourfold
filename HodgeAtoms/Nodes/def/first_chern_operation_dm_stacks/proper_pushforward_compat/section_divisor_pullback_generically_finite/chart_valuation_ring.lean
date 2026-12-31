module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import Mathlib.RingTheory.Valuation.ValuationRing
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import StacksFrontier.Order.HeightCoheight
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A point in a normalization chart over a generic point of codimension at most one
has a valuation ring for its local ring. -/
@[blueprint "normalization_chart_valuation_ring"]
theorem normalizationChart_valuationRing {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (V : IntegralClosedSubstack Y)
    (a : normalizationDatum Y V) (Z : IntegralClosedSubstack a.source)
    (hdim : a.sourceWhole.dimension ≤ Z.dimension + 1)
    (z : dmFiniteTypeProperStacks.points Z.W.toStack)
    (hz : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) z Set.univ)
    (U : Scheme.{u}) [AlgebraicGeometry.IsIntegral U] (p : StackInGroupoids.Hom (schemeStack U) a.source.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) (x : U)
    (hx : dmFiniteTypeProperStacks.pointOfScheme a.source.X U p x = Z.W.pointsMap z) :
    ValuationRing (U.presheaf.stalk x) := by
  have hco : Order.coheight x ≤ 1 := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology a.source.X
    let : Preorder (StackPoints Z.W.toStack) := specializationPreorder _
    let : Preorder (StackPoints a.source.X) := specializationPreorder _
    have : QuasiSober (StackPoints Z.W.toStack) :=
      stackPoints_quasiSober (Z.W.toStackOver a.source)
        (closedSubstack_inherits_stack_properties a.source Z)
    have hZ : (Order.height (show StackPoints Z.W.toStack from z) : WithBot ℕ∞) = Z.dimension :=
      (IsGenericPoint.height_eq_topologicalKrullDim
        (show IsGenericPoint (show StackPoints Z.W.toStack from z) ⊤ from hz)).trans
        (integralClosedSubstack_points_dimension a.source Z)
    let i : StackPoints Z.W.toStack → StackPoints a.source.X := Z.W.pointsMap
    have hi : StrictMono i := by
      intro v w h
      exact ⟨Z.W.pointsMap_embedding.isInducing.specializes_iff.mpr h.1,
        fun h' => h.2 (Z.W.pointsMap_embedding.isInducing.specializes_iff.mp h')⟩
    have hl := Order.height_le_height_apply_of_strictMono i hi z
    have hd : topologicalKrullDim (StackPoints a.source.X) = a.sourceWhole.dimension := by
      have hhomeo : IsHomeomorph a.sourceWhole.W.pointsMap :=
        isHomeomorph_iff_isEmbedding_surjective.mpr ⟨a.sourceWhole.W.pointsMap_embedding,
          a.sourceWhole.W.pointsMap_surjective_of_objects_top a.source_is_whole⟩
      exact (IsHomeomorph.topologicalKrullDim_eq _ hhomeo).symm.trans
        (integralClosedSubstack_points_dimension a.source a.sourceWhole)
    have he : Order.coheight x = Order.coheight (i z) := by
      have heq : StackPoints.ofScheme p x = i z := hx
      rw [← heq]
      exact etaleChart_coheight a.source ⟨a.sourceWhole.isDeligneMumford,
        a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩ p hp x
    have hle : Z.dimension + (Order.coheight x : WithBot ℕ∞) ≤ Z.dimension + 1 := by
      rw [he]
      refine le_trans (add_le_add_left (show Z.dimension ≤
        (Order.height (i z) : WithBot ℕ∞) by rw [← hZ]; exact WithBot.coe_le_coe.mpr hl) _) ?_
      exact (Stacks.Order.height_add_coheight_le_krullDim (i z)).trans
        ((TauCeti.krullDim_le_topologicalKrullDim _).trans (hd.le.trans hdim))
    obtain ⟨n, hn⟩ := integralClosedSubstack_dimension_eq_natCast Z
    rw [hn, ← WithBot.coe_natCast, ← WithBot.coe_one, ← WithBot.coe_add,
      ← WithBot.coe_add] at hle
    exact (ENat.add_le_add_iff_left (by simp : (n : ℕ∞) ≠ ⊤)).mp (WithBot.coe_le_coe.mp hle)
  have hnormal := a.normal_etale_chart U p hp
  let f : U ⟶ Spec (CommRingCat.of K) := a.source.str ((p.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  have : LocallyOfFiniteType f := chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType U p hp
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  by_cases hf : IsField (U.presheaf.stalk x)
  · let := hf.toField
    infer_instance
  have hle : Ring.KrullDimLE 1 (U.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr hco
  have huniq : ∃! P : Ideal (U.presheaf.stalk x), P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨IsLocalRing.maximalIdeal _, ⟨?_, inferInstance⟩, fun P hP => ?_⟩
    · exact fun h => hf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    · exact IsLocalRing.eq_maximalIdeal
        (Ring.krullDimLE_one_iff_of_isPrime_bot.mp hle P hP.1 hP.2)
  have : IsDiscreteValuationRing (U.presheaf.stalk x) :=
    ((IsDiscreteValuationRing.TFAE (U.presheaf.stalk x) hf).out 4 1).mp
      (And.intro (hnormal.isIntegrallyClosed_stalk x) huniq)
  infer_instance

end HodgeAtoms.Stack
