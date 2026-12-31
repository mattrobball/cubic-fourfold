module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_transport_ringinv_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_transport_underlying
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_transport_module

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

set_option backward.isDefEq.respectTransparency false in
/-- Transport across the slice of a representable étale chart using the specified
projection and the dense slice-chart functor. -/
@[blueprint "stack_projective_bundle_etale_chart_slice_transport"]
theorem chartEtaleSliceTransport {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let J := etaleTopology Y.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T)
    ∀ (hDense : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z)),
    letI := hDense
    let F := (sliceChartFunctor hY Z).sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
    ∀ (rEt : Sheaf.RingedToposMorphism R (R.over Z))
      (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) Z)
      (e : η.geometric.L ≅ rEt.geometric.L ⋙ F),
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
          (sheafCompose (J.over Z) (forget CommRingCat.{u + 1})).map rEt.structureMap =
        eEt.hom.app ((sheafCompose J (forget CommRingCat.{u + 1})).obj R) →
      Nonempty (Sheaf.modulePullback R (R.over Z) rEt ≅
        SheafOfModules.overFunctor (ringCatSheaf R) Z) →
      ∃ (vA : Sheaf.RingedToposMorphism (R.over Z) S)
        (sq : Sheaf.RingedToposMorphism.Iso η (Sheaf.RingedToposMorphism.comp rEt vA)),
        Nonempty (vA.geometric.L ≅ F) ∧
        Nonempty (Sheaf.modulePullback (R.over Z) S vA ≅ normalChartSliceModules hY Z) := by
  intro Z J K R S η hDense F rEt eEt _e hStructure hModule
  let := hDense
  let : F.IsEquivalence := by
    dsimp only [F]
    infer_instance
  let E := F.asEquivalence
  let gA : GeometricMorphism (J.over Z) K :=
    { L := E.functor, R := E.inverse, adj := E.toAdjunction }
  letI : @BraidedCategory (Sheaf (J.over Z) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits gA.L := gA.preservesFiniteLimits
  letI : gA.L.Braided := Functor.Braided.ofChosenFiniteProducts gA.L
  let B := (Sheaf.ringedInverseImage gA).obj (R.over Z)
  obtain ⟨sA, hsA, hsAinv, hsAring, hsAinvRing⟩ :=
    chartEtaleSliceTransportRingInvIso hY x hx hDense
  let α' : B ⟶ S := sA.hom ≫ (normalChartSliceStructureIso hY Z).hom
  let vA : Sheaf.RingedToposMorphism (R.over Z) S := ⟨gA, α'⟩
  obtain ⟨e, _hsections, hTransport⟩ :=
    chartEtaleSliceTransportUnderlying hY x hx hDense rEt eEt hStructure sA hsA hsAinv hsAring hsAinvRing
  let t : GeometricMorphism.Iso η.geometric
      (Sheaf.RingedToposMorphism.comp rEt vA).geometric :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage e
  have hSq : (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app R ≫
        (Sheaf.RingedToposMorphism.comp rEt vA).structureMap =
      η.structureMap := by
    let Rtype := (sheafCompose J (forget CommRingCat.{u + 1})).obj R
    let idη := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
      η.geometric).hom.app R
    let idc := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
      (Sheaf.RingedToposMorphism.comp rEt vA).geometric).hom.app R
    let idr := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
      rEt.geometric).hom.app R
    let idg := Sheaf.RingedToposMorphism.underlyingInverseImageIdentification gA
    have F1 : idη ≫ (sheafCompose K (forget CommRingCat.{u + 1})).map
        ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app R) =
        e.hom.app Rtype ≫ idc := by
      ext V x
      rfl
    have F2 : idc ≫ (sheafCompose K (forget CommRingCat.{u + 1})).map
        ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
          rEt.geometric gA).hom.app R) =
        gA.L.map idr ≫ idg.hom.app ((Sheaf.ringedInverseImage rEt.geometric).obj R) := by
      ext V x
      rfl
    have F3 : idg.hom.app ((Sheaf.ringedInverseImage rEt.geometric).obj R) ≫
        (sheafCompose K (forget CommRingCat.{u + 1})).map
          ((Sheaf.ringedInverseImage gA).map rEt.structureMap) =
        gA.L.map ((sheafCompose (J.over Z) (forget CommRingCat.{u + 1})).map
          rEt.structureMap) ≫ idg.hom.app (R.over Z) :=
      (idg.hom.naturality rEt.structureMap).symm
    have hcomp : (Sheaf.RingedToposMorphism.comp rEt vA).structureMap =
        (Sheaf.RingedToposMorphism.inverseImageCompositionComparison
          rEt.geometric gA).hom.app R ≫
          (Sheaf.ringedInverseImage gA).map rEt.structureMap ≫ α' := rfl
    have hStar : idη ≫ (sheafCompose K (forget CommRingCat.{u + 1})).map η.structureMap =
        e.hom.app Rtype ≫
          F.map (idr ≫ (sheafCompose (J.over Z) (forget CommRingCat.{u + 1})).map
            rEt.structureMap) ≫ idg.hom.app (R.over Z) ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map α' :=
      hTransport
    have key : idη ≫ (sheafCompose K (forget CommRingCat.{u + 1})).map
        ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app R ≫
          (Sheaf.RingedToposMorphism.comp rEt vA).structureMap) =
        idη ≫ (sheafCompose K (forget CommRingCat.{u + 1})).map η.structureMap := by
      rw [hStar, hcomp]
      simp only [Functor.map_comp, ← Category.assoc]
      rw [F1, Category.assoc (e.hom.app Rtype) idc _, F2]
      simp only [← Category.assoc]
      rw [Category.assoc (e.hom.app Rtype ≫ gA.L.map idr)
        (idg.hom.app ((Sheaf.ringedInverseImage rEt.geometric).obj R)) _, F3]
      simp only [← Category.assoc]
      rw [Category.assoc (e.hom.app Rtype ≫ gA.L.map idr) _ _,
        Category.assoc (e.hom.app Rtype) (gA.L.map idr) _,
        ← Category.assoc (gA.L.map idr) _ _, ← Functor.map_comp]
      simp only [Category.assoc]
      rfl
    apply (sheafCompose K (forget CommRingCat.{u + 1})).map_injective
    have key2 := congrArg (fun f => (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
      η.geometric).inv.app R ≫ f) key
    simpa only [idη, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] using key2
  have hMod : Nonempty (Sheaf.modulePullback (R.over Z) S vA ≅
      normalChartSliceModules hY Z) :=
    chartEtaleSliceTransportModule hY x hx hDense sA hsAring hsAinvRing
  exact ⟨vA, ⟨t, hSq⟩, ⟨Iso.refl F⟩, hMod⟩

end HodgeAtoms.Stack
