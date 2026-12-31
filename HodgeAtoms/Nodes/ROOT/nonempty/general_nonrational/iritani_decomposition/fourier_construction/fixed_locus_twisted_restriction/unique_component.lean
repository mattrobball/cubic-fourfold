module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_component
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.open_complement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory
theorem bigJFixed_unique_component {B : Scheme.{0}} (X : StackOver B) (hX : IsSeparatedDMFiniteType X)
    (A : ConnectedComponents (StackPoints X.X) → StackOver B)
    (j : ∀ c, StackOver.Hom (A c) X)
    (hj : ∀ c, IsStackConnectedComponentInclusion (j c).left c)
    (U : Scheme.{0}) [ConnectedSpace U]
    (z : X.X.toSchPseudofunctor.obj ⟨op U⟩) :
    ∃! d, ∃ w : (A d).X.toSchPseudofunctor.obj ⟨op U⟩,
      Nonempty (((j d).left.app ⟨op U⟩).toFunctor.obj w ≅ z) := by
  let p := StackPoints.ofObj (X := X.X) z
  have hp : Continuous p := ofObj_continuous z
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  let d := ConnectedComponents.mk (p u)
  have hm (t : U) : p t ∈ Set.range (stackPointsMap (j d).left) := by
    rw [isStackConnectedComponentInclusion_range_eq (hj d)]
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq
      ((isPreconnected_range hp).subset_connectedComponent (Set.mem_range_self t)
        (Set.mem_range_self u)))
  refine ⟨d,?_,?_⟩
  · obtain ⟨Z,e,he,⟨θ⟩,-⟩ := torsorOpenBundle_openComplement_exists hX (j d)
      (isStackConnectedComponentInclusion_open (hj d))
    let i := (Z.openComplement X).2
    have avoid : (Z.openComplementObjects X.X).prop ⟨op U⟩ z := by
      intro K _ f hf
      let t := IsLocalRing.closedPoint K
      obtain ⟨a,ha⟩ := hm (f t)
      have hr : p (f t) ∈ Set.range (stackPointsMap (Z.openComplement X).2.left) :=
        ⟨stackPointsMap e.left a,(congrFun (stackPointsMap_comp_of_iso e.left i.left
          (j d).left θ) a).trans ha⟩
      rw [range_openComplement_eq] at hr
      let b : Z.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ := ⟨_,hf⟩
      apply hr
      refine ⟨StackPoints.ofObj b t,?_⟩
      rw [stackPointsMap_ofObj_eq]
      exact ofObj_map f z t
    let q : (Z.openComplement X).1.X.toSchPseudofunctor.obj ⟨op U⟩ := ⟨z,avoid⟩
    have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he U
    let E := (e.left.app ⟨op U⟩).toFunctor
    let w := E.objPreimage q
    let a := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{0, 1}
      (⟨op U⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)).toPrelaxFunctor.map₂Iso θ
    exact ⟨w,⟨((Cat.Hom.toNatIso a).app w).symm ≪≫
      (i.left.app ⟨op U⟩).toFunctor.mapIso (E.objObjPreimageIso q)⟩⟩
  · rintro c ⟨w,⟨e⟩⟩
    have hc : p u ∈ Set.range (stackPointsMap (j c).left) := by
      refine ⟨StackPoints.ofObj w u,?_⟩
      rw [stackPointsMap_ofObj_eq]
      exact ofObj_eq_of_iso e u
    rw [isStackConnectedComponentInclusion_range_eq (hj c)] at hc
    exact (show ConnectedComponents.mk (p u) = c from hc).symm
end HodgeAtoms
