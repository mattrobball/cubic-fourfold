module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.slice_chart_geometric_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.chart_induced_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedComp_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedTwoMorphism_underlying

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The slice projection composed with the slice-chart ringed morphism of a chart
`U` is the induced étale ringed-topos morphism of the chart map `U.v`: its inverse
image is restriction along the composite-chart functor, which is the inverse image
of the induced morphism, and the structure maps agree by the ring compatibility of
the projection. -/
@[blueprint "stacks_08F4_slice_projection_induced_chart"]
theorem stacks08F4SliceProjectionInducedChart
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (rEt : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      ((structureSheafCommRing X.toSchPseudofunctor).over U))
    (eEt : rEt.geometric.L ≅ (etaleTopology X.toSchPseudofunctor).overPullback (Type (u + 1)) U)
    (hRingEt : (underlyingInverseImageIdentification rEt.geometric).hom.app
        (structureSheafCommRing X.toSchPseudofunctor) ≫
      (sheafCompose ((etaleTopology X.toSchPseudofunctor).over U)
        (forget CommRingCat.{u + 1})).map rEt.structureMap =
      eEt.hom.app ((sheafCompose (etaleTopology X.toSchPseudofunctor)
        (forget CommRingCat.{u + 1})).obj (structureSheafCommRing X.toSchPseudofunctor))) :
    Nonempty (Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt (sliceChartRingedMorphism hX U))
      (inducedEtaleRingedToposMorphism U.v hX (algebraicSpace_isDeligneMumford U.V))) := by
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology (ofAlgSpace U.V).toSchPseudofunctor
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S := structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor
  let η := inducedEtaleRingedToposMorphism U.v hX (algebraicSpace_isDeligneMumford U.V)
  let v := sliceChartRingedMorphism hX U
  let hd := sliceChartDense hX U
  let F := (sliceChartFunctor hX U).sheafPushforwardContinuous (Type (u + 1)) K (J.over U)
  obtain ⟨e, -, he⟩ := chartInducedRestriction hX U hd
  obtain ⟨a, ha⟩ := sliceChartRingedRestriction hX U
  let b : (rEt.comp v).geometric.L ≅ η.geometric.L :=
    Functor.isoWhiskerLeft rEt.geometric.L a ≪≫ Functor.isoWhiskerRight eEt F ≪≫ e.symm
  let t : GeometricMorphism.Iso (rEt.comp v).geometric η.geometric :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage b
  refine ⟨⟨t, ?_⟩⟩
  let O := (sheafCompose J (forget CommRingCat.{u + 1})).obj R
  let O' := (sheafCompose K (forget CommRingCat.{u + 1})).obj S
  let π := sheafCompose K (forget CommRingCat.{u + 1})
  let c := underlyingInverseImageIdentification (rEt.comp v).geometric
  have split : c.hom.app R ≫ π.map (rEt.comp v).structureMap =
      v.geometric.L.map (eEt.hom.app O) ≫
        (underlyingInverseImageIdentification v.geometric).hom.app (R.over U) ≫
          π.map v.structureMap := by
    apply ((rEt.comp v).geometric.adj.homEquiv O O').injective
    refine (ringedComp_underlying_transpose rEt v).trans ?_
    change rEt.geometric.adj.homEquiv O _
        ((underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
          (sheafCompose (J.over U) (forget CommRingCat.{u + 1})).map rEt.structureMap) ≫
        rEt.geometric.R.map (v.geometric.adj.homEquiv _ O'
          ((underlyingInverseImageIdentification v.geometric).hom.app (R.over U) ≫
            π.map v.structureMap)) =
      (rEt.geometric.adj.comp v.geometric.adj).homEquiv O O' _
    rw [hRingEt, Adjunction.comp_homEquiv]
    change _ = rEt.geometric.adj.homEquiv O (v.geometric.R.obj O')
      (v.geometric.adj.homEquiv (rEt.geometric.L.obj O) O'
        (v.geometric.L.map (eEt.hom.app O) ≫
          (underlyingInverseImageIdentification v.geometric).hom.app (R.over U) ≫
          π.map v.structureMap))
    rw [v.geometric.adj.homEquiv_naturality_left]
    exact (rEt.geometric.adj.homEquiv_naturality_right (eEt.hom.app O)
      (v.geometric.adj.homEquiv _ O'
        ((underlyingInverseImageIdentification v.geometric).hom.app (R.over U) ≫
          π.map v.structureMap))).symm
  apply π.map_injective
  apply (cancel_epi (c.hom.app R)).mp
  rw [Functor.map_comp, ← Category.assoc, split]
  have ht : c.hom.app R ≫ π.map
      ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app R) =
      b.hom.app O ≫ (underlyingInverseImageIdentification η.geometric).hom.app R := by
    have hα : t.alpha = b :=
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections b).1
    exact (ringedTwoMorphism_underlying (R := R) t).trans
      (congrArg (fun i : (rEt.comp v).geometric.L ≅ η.geometric.L =>
        i.hom.app O ≫ (underlyingInverseImageIdentification η.geometric).hom.app R) hα)
  rw [ht, Category.assoc]
  change (a.hom.app (rEt.geometric.L.obj O) ≫ F.map (eEt.hom.app O) ≫ e.inv.app O) ≫
      ((underlyingInverseImageIdentification η.geometric).hom.app R ≫ π.map η.structureMap) =
    v.geometric.L.map (eEt.hom.app O) ≫
      (underlyingInverseImageIdentification v.geometric).hom.app (R.over U) ≫ π.map v.structureMap
  rw [he, ha]
  let σ := π.map (normalChartSliceStructureIso hX U).hom
  simp only [Category.assoc]
  refine Eq.trans ?_ (a.hom.naturality_assoc (eEt.hom.app O) σ).symm
  exact congrArg (fun k => a.hom.app (rEt.geometric.L.obj O) ≫ F.map (eEt.hom.app O) ≫ k)
    (e.inv_hom_id_app_assoc O σ)

end HodgeAtoms.Stack
