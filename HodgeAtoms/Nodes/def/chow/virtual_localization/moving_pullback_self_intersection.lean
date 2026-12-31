module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.general
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.vertex_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.affine_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.is_induced_by.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chart_local
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.field_test
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chart_arc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.rees_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.saturated_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_dense

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The localized self-intersection formula for the resolution of the moving virtual normal
complex, allowing the rank of its degree-zero bundle to vary across the fixed stack. -/
@[blueprint "moving_pullback_self_intersection"]
theorem movingPullbackSelfIntersection {k : Type u} [Field k]
    {D : TorusObstructionFixedData k} (R : MovingBundleResolution D) :
    let N := (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle
    ∃ hi : IsProperMorphismDMStacks D.fixed.isDM D.ambient.isDM
        (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1)))
          D.fixed.stack D.fixed.action D.ambient.stack D.ambient.action D.equivariantInclusion),
      ∀ a : LocalizedEquivariantChow D.fixed,
        localizedMovingVirtualPullback R
          (localizedEquivariantChowPushforward D.fixed D.ambient D.equivariantInclusion hi a) =
        localizedRankwiseTopChernCap D.fixed N a := by
  have heq : localizedMovingVirtualPullback R =
      localizedConormalSurjectionPullback D.equivariantInclusion D.inclusion.closed
        (descendedMovingBundleChoice R).conormal := by
    apply LinearMap.ext
    intro x
    induction x using LocalizedEquivariantChow.inductionOn with
    | tmul b x =>
      rw [localizedMovingVirtualPullback_tmul, movingVirtualPullback_eq_conormal,
        localizedConormalSurjectionPullback_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [heq]
  refine localizedConormalSurjectionPullback_push_of_induced_vertex D.equivariantInclusion
    D.inclusion.closed (descendedMovingBundleChoice R).conormal ?_
  intro s W Z w hw hW hZ hwProp F X f hf N pW pZ cell hsq hpZ q G hG a hs₀ T
  obtain ⟨χ, hcomm, hcharts⟩ := (G.isInducedBy_iff pZ cell q).mp hG
  refine specialization_vertex_of_image hZ hwProp G a hs₀ T χ ?_
  intro I L hi hd hn ho
  obtain ⟨B, j, A, α, β, hT, hU, het, hsur, hcart, hj, hA, hab, sq⟩ :=
    exists_affine_conormal_square hZ hw cell hsq hpZ
  obtain ⟨cmp, σ, dB, cB, hσ, hsg, hdB, hparam, hcB, m, hm, he, hcompat⟩ :=
    hcharts B het j hj A hA α β hab sq
  have hje := isRepresentableWith_fst_of_isTwoCartesian hcart het
  have hjs := isRepresentableWith_fst_of_isTwoCartesian hcart hsur
  constructor
  · intro S x hx
    obtain ⟨-, θ, -⟩ := chartClauseCompatible_exists χ hcomm B j hj σ dB cB hsg cmp m hm hcompat
    refine chart_local_image_of_comparison _ L.W G.embed.left G.bundle.zero σ cB dB
      (isRepresentableWith_fst_of_isTwoCartesian hcB hje)
      (isRepresentableWith_fst_of_isTwoCartesian hcB hjs) θ x hx ?_
    intro Q hQ u r hr
    refine ⟨_, bundle_iso_zero_of_saturated_chart G.bundle B.immersion σ hσ _ _ m hm he u r ?_⟩
    refine G.deformation.exists_regular_rees_family L hn ?_ B.immersion _ B.t het hsur j
      hcart dB hdB hparam (r.base ≫ σ) hr
    have hl : L.W ≤ I.W.inverseImage G.deformation.projection.left := by
      apply IntegralClosedSubstack.le_of_openComplement L G.deformation.zero _ hn
      rw [ho, G.deformation.openProjection_left]
      refine ClosedSubstack.le_iff.mpr fun R x hx => ?_
      refine (ClosedSubstack.mem_inverseImage_iff _ _ R x).mpr ?_
      refine (ClosedSubstack.mem_inverseImage_iff I.W G.deformation.projection.left R _).mpr ?_
      exact (ClosedSubstack.mem_inverseImage_iff I.W _ R x).mp hx
    intro P z hz
    have hy := (ClosedSubstack.mem_inverseImage_iff I.W G.deformation.projection.left _ _).mp
      (ClosedSubstack.le_iff.mp hl _ _ hz)
    obtain ⟨y, -, e⟩ := (hi P _).mp hy
    exact ⟨y, e⟩
  · intro b
    obtain ⟨K, hK, y, hy, hpt⟩ := exists_field_chart_test j hje hjs T.val.W b
    obtain ⟨z, hz, ez⟩ := G.deformation.lift_chart_arc I.W L.W ho B.immersion _ B.t j
      hcart dB hdB hparam y ((hi _ _).mpr ⟨_, hy, ⟨Iso.refl _⟩⟩)
    obtain ⟨hS, heq⟩ := hpt ez
    exact ⟨_, hS, z, hz, heq⟩

end HodgeAtoms
