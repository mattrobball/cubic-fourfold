module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.cotangent_degree_restriction
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.two_term.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_single_zero_map_support
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_single_zero_map_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSetExchange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionStructureMapCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_composition_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- Degree restriction commutes with pullback along a map of semisimplicial algebraic spaces:
restricting the total-site pullback of a module to degree `n` is the level-`n` pullback of its
degree-`n` restriction. -/
theorem degreeModuleRestriction_modulePullback_iso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (d : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf Y))) :
    Nonempty ((SimplicialSpaceEtaleSite.degreeModuleRestriction X n).obj
        ((modulePullback (SimplicialSpaceEtaleSite.structureSheaf Y)
          (SimplicialSpaceEtaleSite.structureSheaf X) (Ringed d)).obj N) ≅
      (modulePullback
        (structureSheafCommRing (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (SpaceMap (d.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n)))).obj
        ((SimplicialSpaceEtaleSite.degreeModuleRestriction Y n).obj N)) := by
  classical
  let JX := SimplicialSpaceEtaleSite.topology X
  let JY := SimplicialSpaceEtaleSite.topology Y
  let KX := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor
  let KY := etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor
  let F := SimplicialSpaceEtaleSite.degreeInclusion X n
  let FY := SimplicialSpaceEtaleSite.degreeInclusion Y n
  have hcontX : F.IsContinuous KX JX :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n H)⟩
  have hcontY : FY.IsContinuous KY JY :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf Y n H)⟩
  have hcocontX : F.IsCocontinuous KX JX :=
    simplicial_degreeInclusion_isCocontinuous_aux X n
  have hcocontY : FY.IsCocontinuous KY JY :=
    simplicial_degreeInclusion_isCocontinuous_aux Y n
  let g : GeometricMorphism JY JX := (Ringed d).geometric
  let Rn : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (X.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism (SpaceMap (d.app n))
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))
  let gn := Rn.geometric
  let resX : Sheaf JX (Type (u + 1)) ⥤ Sheaf KX (Type (u + 1)) :=
    F.sheafPushforwardContinuous (Type (u + 1)) KX JX
  let resY : Sheaf JY (Type (u + 1)) ⥤ Sheaf KY (Type (u + 1)) :=
    FY.sheafPushforwardContinuous (Type (u + 1)) KY JY
  let resXCR : Sheaf JX CommRingCat.{u + 1} ⥤ Sheaf KX CommRingCat.{u + 1} :=
    F.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX
  let resYCR : Sheaf JY CommRingCat.{u + 1} ⥤ Sheaf KY CommRingCat.{u + 1} :=
    FY.sheafPushforwardContinuous CommRingCat.{u + 1} KY JY
  let OX := SimplicialSpaceEtaleSite.structureSheaf X
  let OY := SimplicialSpaceEtaleSite.structureSheaf Y
  let OXn := structureSheafCommRing (ofAlgSpace (X.obj n)).toSchPseudofunctor
  let OYn := structureSheafCommRing (ofAlgSpace (Y.obj n)).toSchPseudofunctor
  let rX : Sheaf.RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf X) OXn :=
    let geo : GeometricMorphism JX KX :=
      { L := resX
        R := F.sheafPushforwardCocontinuous (Type (u + 1)) KX JX
        adj := F.sheafAdjunctionCocontinuous (Type (u + 1)) KX JX
        preservesFiniteLimits := inferInstance }
    let β : OXn ≅ resXCR.obj OX :=
      ObjectProperty.isoMk _ (simplicialDegreeStructureSheafIso (X := X) n)
    let α := ringedInverseImageIsoOfIso geo F OX (Iso.refl resX)
    ⟨geo, (α ≪≫ β.symm).hom⟩
  let rY : Sheaf.RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf Y) OYn :=
    let geo : GeometricMorphism JY KY :=
      { L := resY
        R := FY.sheafPushforwardCocontinuous (Type (u + 1)) KY JY
        adj := FY.sheafAdjunctionCocontinuous (Type (u + 1)) KY JY
        preservesFiniteLimits := inferInstance }
    let β : OYn ≅ resYCR.obj OY :=
      ObjectProperty.isoMk _ (simplicialDegreeStructureSheafIso (X := Y) n)
    let α := ringedInverseImageIsoOfIso geo FY OY (Iso.refl resY)
    ⟨geo, (α ≪≫ β.symm).hom⟩
  let eStar := degreeRestriction_setDirectIso d n
  let α_nat := (mateEquiv g.adj gn.adj).symm eStar.hom
  have hα_iso : IsIso α_nat := degreeRestriction_setInverseMap_isIso d n
  let a : (resY ⋙ gn.L) ≅ (g.L ⋙ resX) := asIso α_nat
  let f₁ : Sheaf.RingedToposMorphism
      (SimplicialSpaceEtaleSite.structureSheaf Y) OXn :=
    rY.comp Rn
  let f₂ : Sheaf.RingedToposMorphism
      (SimplicialSpaceEtaleSite.structureSheaf Y) OXn :=
    (Ringed d).comp rX
  let t : GeometricMorphism.Iso f₁.geometric f₂.geometric :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a
  let QJX := sheafCompose JX (forget CommRingCat.{u + 1})
  let QJY := sheafCompose JY (forget CommRingCat.{u + 1})
  let QKX := sheafCompose KX (forget CommRingCat.{u + 1})
  let QKY := sheafCompose KY (forget CommRingCat.{u + 1})
  let O : Sheaf JY (Type (u + 1)) := QJY.obj OY
  let H : Sheaf JX (Type (u + 1)) := g.L.obj O
  let T : Sheaf KX (Type (u + 1)) := resX.obj H
  let On : Sheaf KY (Type (u + 1)) := QKY.obj OYn
  let βYhom : resYCR.obj OY ⟶ OYn :=
    ⟨(simplicialDegreeStructureSheafIso (X := Y) n).inv⟩
  let βXhom : resXCR.obj OX ⟶ OXn :=
    ⟨(simplicialDegreeStructureSheafIso (X := X) n).inv⟩
  obtain ⟨αiso, hcompat, hunit⟩ := degreeRestriction_structureMap_unit d n
  dsimp only at hcompat hunit
  -- The structure map comparison on the middle square.
  have hmat :
      gn.adj.homEquiv (resY.obj O) T (a.hom.app O) =
        resY.map (g.adj.unit.app O) ≫ eStar.hom.app (g.L.obj O) := by
    rw [Adjunction.homEquiv_apply]
    exact (unit_mateEquiv_symm g.adj gn.adj eStar.hom O).symm
  -- The inverse of the degree structure-sheaf identification of `Y`.
  let βYIso : resYCR.obj OY ≅ OYn :=
    { hom := βYhom
      inv := ⟨(simplicialDegreeStructureSheafIso (X := Y) n).hom⟩
      hom_inv_id := by
        apply Sheaf.hom_ext
        exact (simplicialDegreeStructureSheafIso (X := Y) n).inv_hom_id
      inv_hom_id := by
        apply Sheaf.hom_ext
        exact (simplicialDegreeStructureSheafIso (X := Y) n).hom_inv_id }
  let b : On ⟶ resY.obj O :=
    ⟨Functor.whiskerRight (simplicialDegreeStructureSheafIso (X := Y) n).hom
      (forget CommRingCat.{u + 1})⟩
  have hb_eq : b = QKY.map βYIso.inv := by
    apply Sheaf.hom_ext
    ext V x
    rfl
  have hαinv_eq : QKX.map αiso.inv = gn.L.map b ≫ a.hom.app O := by
    apply (gn.adj.homEquiv On T).injective
    rw [hunit, ← hmat, Adjunction.homEquiv_naturality_left]
  have hb_binv : QKY.map βYIso.inv ≫ QKY.map βYIso.hom = 𝟙 On := by
    rw [← QKY.map_comp, βYIso.inv_hom_id]
    exact QKY.map_id OYn
  have hbinv_b : QKY.map βYIso.hom ≫ QKY.map βYIso.inv = 𝟙 (resY.obj O) := by
    rw [← QKY.map_comp, βYIso.hom_inv_id]
    exact QKY.map_id (resYCR.obj OY)
  -- Underlying structure maps of the degree restriction morphisms.
  have hαX_under :
      QKX.map (ringedInverseImageIsoOfIso rX.geometric F OX (Iso.refl resX)).hom = 𝟙 _ := by
    apply Sheaf.hom_ext
    ext V x
    change ((ringedInverseImageIsoOfIso rX.geometric F OX (Iso.refl resX)).hom.hom.app V) x = x
    rw [ringedInverseImageIsoOfIso_hom_app]
    rfl
  have hαY_under :
      QKY.map (ringedInverseImageIsoOfIso rY.geometric FY OY (Iso.refl resY)).hom = 𝟙 _ := by
    apply Sheaf.hom_ext
    ext V x
    change ((ringedInverseImageIsoOfIso rY.geometric FY OY (Iso.refl resY)).hom.hom.app V) x = x
    rw [ringedInverseImageIsoOfIso_hom_app]
    rfl
  have hrX_under : QKX.map rX.structureMap = QKX.map βXhom := by
    have hr : rX.structureMap =
        (ringedInverseImageIsoOfIso rX.geometric F OX (Iso.refl resX)).hom ≫ βXhom := by
      rfl
    rw [hr, Functor.map_comp]
    exact Eq.trans
      (congrArg (fun m => m ≫ QKX.map βXhom) hαX_under)
      (Category.id_comp _)
  have hrY_under : QKY.map rY.structureMap = QKY.map βYhom := by
    have hr : rY.structureMap =
        (ringedInverseImageIsoOfIso rY.geometric FY OY (Iso.refl resY)).hom ≫ βYhom := by
      rfl
    rw [hr, Functor.map_comp]
    exact Eq.trans
      (congrArg (fun m => m ≫ QKY.map βYhom) hαY_under)
      (Category.id_comp _)
  -- Underlying structure maps of the two composites.
  have hf₂_under :
      QKX.map f₂.structureMap =
        QKX.map (resXCR.map (Ringed d).structureMap ≫ βXhom) := by
    have hcomp := ringedComposite_underlyingStructureMap (Ringed d) rX
    change QKX.map f₂.structureMap =
      rX.geometric.L.map (QJX.map (Ringed d).structureMap) ≫
        QKX.map rX.structureMap at hcomp
    rw [hcomp, hrX_under, QKX.map_comp]
    have hnatural : QKX.map (resXCR.map (Ringed d).structureMap) =
        rX.geometric.L.map (QJX.map (Ringed d).structureMap) := rfl
    rw [hnatural]
  have hf₂_α :
      QKX.map f₂.structureMap = QKX.map (αiso.hom ≫ Rn.structureMap) := by
    rw [hf₂_under, hcompat, Functor.map_comp]
  have hf₁_under :
      QKX.map f₁.structureMap =
        gn.L.map (QKY.map βYIso.hom) ≫ QKX.map Rn.structureMap := by
    have hcomp := ringedComposite_underlyingStructureMap rY Rn
    change QKX.map f₁.structureMap =
      Rn.geometric.L.map (QKY.map rY.structureMap) ≫
        QKX.map Rn.structureMap at hcomp
    rw [hcomp, hrY_under]
  -- Compatibility of the ringed-topos square.
  have hfaith : ∀ {A B : Sheaf KX CommRingCat.{u + 1}} (u v : A ⟶ B),
      QKX.map u = QKX.map v → u = v := by
    intro A B u v huv
    ext U x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom huv) U) x
  have hringed : (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app OY ≫
      f₂.structureMap = f₁.structureMap := by
    apply hfaith
    rw [Functor.map_comp]
    have halpha_t :
        QKX.map ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app OY) =
          a.hom.app O := rfl
    rw [halpha_t]
    have hbinv_eq : a.hom.app O = gn.L.map (QKY.map βYIso.hom) ≫ QKX.map αiso.inv := by
      have hbb :
          gn.L.map (QKY.map βYIso.hom) ≫ gn.L.map b =
            𝟙 (gn.L.obj (resY.obj O)) := by
        calc
          gn.L.map (QKY.map βYIso.hom) ≫ gn.L.map b
              = gn.L.map (QKY.map βYIso.hom) ≫ gn.L.map (QKY.map βYIso.inv) := by rw [hb_eq]
          _ = gn.L.map (QKY.map βYIso.hom ≫ QKY.map βYIso.inv) :=
                (gn.L.map_comp _ _).symm
          _ = gn.L.map (𝟙 (resY.obj O)) := congrArg gn.L.map hbinv_b
          _ = 𝟙 (gn.L.obj (resY.obj O)) := gn.L.map_id _
      calc
        a.hom.app O
            = 𝟙 (gn.L.obj (resY.obj O)) ≫ a.hom.app O := (Category.id_comp _).symm
        _ = (gn.L.map (QKY.map βYIso.hom) ≫ gn.L.map b) ≫ a.hom.app O := by rw [hbb]
        _ = gn.L.map (QKY.map βYIso.hom) ≫ (gn.L.map b ≫ a.hom.app O) :=
              Category.assoc _ _ _
        _ = gn.L.map (QKY.map βYIso.hom) ≫ QKX.map αiso.inv := by rw [← hαinv_eq]
    rw [hbinv_eq]
    rw [Category.assoc]
    rw [hf₂_α]
    have hcancel :
        QKX.map αiso.inv ≫ QKX.map (αiso.hom ≫ Rn.structureMap) =
          QKX.map Rn.structureMap := by
      have h : QKX.map αiso.inv ≫ QKX.map αiso.hom = 𝟙 _ := by
        rw [← QKX.map_comp, αiso.inv_hom_id]
        exact QKX.map_id _
      calc
        QKX.map αiso.inv ≫ QKX.map (αiso.hom ≫ Rn.structureMap)
            = QKX.map αiso.inv ≫
                (QKX.map αiso.hom ≫ QKX.map Rn.structureMap) := by
              rw [QKX.map_comp]
        _ = (QKX.map αiso.inv ≫ QKX.map αiso.hom) ≫
                QKX.map Rn.structureMap := (Category.assoc _ _ _).symm
        _ = 𝟙 _ ≫ QKX.map Rn.structureMap := by rw [h]
        _ = QKX.map Rn.structureMap := Category.id_comp _
    rw [hcancel, hf₁_under]
  let e : Sheaf.RingedToposMorphism.Iso f₁ f₂ :=
    Sheaf.RingedToposMorphism.Iso.mk t hringed
  have hXeq : simplicialDegreeRingedRestriction X n = rX := by
    rw [simplicialDegreeRingedRestriction_eq X n]
  have hYeq : simplicialDegreeRingedRestriction Y n = rY := by
    rw [simplicialDegreeRingedRestriction_eq Y n]
  obtain ⟨eX'⟩ := simplicialDegreeRingedRestriction_module X n
  obtain ⟨eY'⟩ := simplicialDegreeRingedRestriction_module Y n
  let eX : modulePullback OX OXn rX ≅
      SimplicialSpaceEtaleSite.degreeModuleRestriction X n := hXeq ▸ eX'
  let eY : modulePullback OY OYn rY ≅
      SimplicialSpaceEtaleSite.degreeModuleRestriction Y n := hYeq ▸ eY'
  let η : (modulePullback OY OX (Ringed d) ⋙
        SimplicialSpaceEtaleSite.degreeModuleRestriction X n) ≅
      (SimplicialSpaceEtaleSite.degreeModuleRestriction Y n ⋙
        modulePullback OYn OXn Rn) :=
    (Functor.isoWhiskerLeft (modulePullback OY OX (Ringed d)) eX).symm ≪≫
      (modulePullbackCompIso (Ringed d) rX).symm ≪≫
      (modulePullbackTwoIso e).symm ≪≫
      modulePullbackCompIso rY Rn ≪≫
      Functor.isoWhiskerRight eY (modulePullback OYn OXn Rn)
  exact ⟨η.app N⟩

section LevelwiseQcoh

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- Each cohomology sheaf of the corrected Čech cotangent model restricts to a quasi-coherent
module in every semisimplicial degree. -/
theorem smoothRelativeCotangentOnCech_homology_degreeRestriction_isQuasicoherent
    {B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S₀))
    (hSm : IsSmoothOver ⟨B, h⟩)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB aB))))]
    (i : ℤ) (n : SemiSimplexCategoryᵒᵖ) :
    ((SimplicialSpaceEtaleSite.degreeModuleRestriction (representedSmoothCech B hB aB) n).obj
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _
        (ComplexShape.up ℤ) i).obj
          (DerivedCategory.Q.obj
            (smoothRelativeCotangentOnCech h hB hS aS aB k comm)))).IsQuasicoherent := by
  classical
  let U := representedSmoothCech B hB aB
  let t := smoothAtlasCechMap h hB hS aS aB k comm
  let D := smoothAtlasSplitPair h hB hS aS aB k comm
  let W := D.W
  let F := SimplicialSpaceEtaleSite.degreeModuleRestriction U n
  let Rdeg : Sheaf (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor) RingCat.{u + 1} :=
    ringCatSheaf (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
  haveI hsmall : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} Rdeg) :=
    smallEtaleHasDerivedCategory (ofAlgSpace (U.obj n))
  haveI hcechW : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf W))) :=
    cechSiteHasDerivedCategory W
  haveI hws : Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass
      (SheafOfModules.isQuasicoherent Rdeg) :=
    isWeakSerreClass_isQuasicoherent_smallRing_aux
      (X := ofAlgSpace (U.obj n)) (algebraicSpace_isDeligneMumford (U.obj n))
  haveI hker : (SheafOfModules.isQuasicoherent Rdeg).IsClosedUnderKernels :=
    hws.toIsClosedUnderKernels
  haveI hcoker : (SheafOfModules.isQuasicoherent Rdeg).IsClosedUnderCokernels :=
    hws.toIsClosedUnderCokernels
  haveI hiso : (SheafOfModules.isQuasicoherent Rdeg).IsClosedUnderIsomorphisms :=
    hws.toIsClosedUnderIsomorphisms
  obtain ⟨Z₀, hZ₀, hPZ₀⟩ := hws.toContainsZero.exists_zero
  have qc_zero : ∀ {N : SheafOfModules.{u + 1} Rdeg},
      IsZero N → N.IsQuasicoherent := fun {N} hN =>
    (SheafOfModules.isQuasicoherent Rdeg).prop_of_iso (hN.iso hZ₀).symm hPZ₀
  haveI hFadd : F.Additive :=
    SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U n
  haveI hFlim : CategoryTheory.Limits.PreservesFiniteLimits F :=
    CategoryTheory.exactFunctor.preservesFiniteLimits
      (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor U n)
  haveI hFcolim : CategoryTheory.Limits.PreservesFiniteColimits F :=
    CategoryTheory.exactFunctor.preservesFiniteColimits
      (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor U n)
  -- Replace the corrected complex by the two-term mapping cone.
  have htS : ∀ q : SemiSimplexCategoryᵒᵖ, smoothSpaceHom (t.app q) :=
    smoothAtlasCechMap_smooth h hB hSm aS aB k comm hlift
  have hAug : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique (Ringed t).structureMap).choose) :=
    (simplicial_smooth_cotangent_comparison t htS).1
  obtain ⟨M, m, ⟨eM⟩, ⟨eC⟩⟩ :=
    cechCotangentCochainSplit_exists_twoTerm_iso t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht hAug
  let G : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))) ℤ :=
    CochainComplex.mappingCocone
      ((CochainComplex.singleFunctor (SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))) 0).map m)
  have hCeq : smoothRelativeCotangentOnCech h hB hS aS aB k comm =
      cechCotangentCochainSplit t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht := by
    dsimp only [t, D]
    exact smoothRelativeCotangentOnCech_eq h hB hS aS aB k comm
  let eC' : DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS aS aB k comm) ≅
      DerivedCategory.Q.obj G :=
    (eqToIso (congrArg (fun Z => DerivedCategory.Q.obj Z) hCeq)) ≪≫
      (by simpa only [G, U] using eC)
  let Htot := HomologicalComplexUpToQuasiIso.homologyFunctor
    (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))
    (ComplexShape.up ℤ) i
  let eH := Htot.mapIso eC'
  -- Quasi-coherence of the two terms of the cone after degree restriction.
  let Ωt : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)) :=
    (sheafDifferentialPair (Ringed t).structureMap).1
  let Ωp1 : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf W)) :=
    (sheafDifferentialPair (Ringed D.p₁).structureMap).1
  have hΩt : (F.obj Ωt).IsQuasicoherent := by
    simpa only [F, Ωt] using sheafDifferentialPair_degreeRestriction_isQuasicoherent t n
  have hWΩ : ((SimplicialSpaceEtaleSite.degreeModuleRestriction W n).obj Ωp1).IsQuasicoherent := by
    simpa only [W, Ωp1] using
      sheafDifferentialPair_degreeRestriction_isQuasicoherent D.p₁ n
  obtain ⟨eStep1⟩ := degreeModuleRestriction_modulePullback_iso D.d n Ωp1
  let gd : StackInGroupoids.Hom (ofAlgSpace (U.obj n)) (ofAlgSpace (W.obj n)) :=
    SpaceMap (D.d.app n)
  let RnD : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (W.obj n)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism gd
      (algebraicSpace_isDeligneMumford (W.obj n))
      (algebraicSpace_isDeligneMumford (U.obj n))
  have hRnQ : ((modulePullback
        (structureSheafCommRing (ofAlgSpace (W.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        RnD).obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction W n).obj Ωp1)).IsQuasicoherent :=
    HodgeAtoms.Stack.modulePullback_isQuasicoherent gd
      (algebraicSpace_isDeligneMumford (W.obj n))
      (algebraicSpace_isDeligneMumford (U.obj n))
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction W n).obj Ωp1) hWΩ
  have hFM : (F.obj M).IsQuasicoherent := by
    have hiso : F.obj M ≅
        (modulePullback
          (structureSheafCommRing (ofAlgSpace (W.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
          RnD).obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction W n).obj Ωp1) :=
      (F.mapIso eM) ≪≫ eStep1
    exact (SheafOfModules.isQuasicoherent Rdeg).prop_of_iso hiso.symm hRnQ
  -- The degree-restricted cone has quasi-coherent terms.
  let K : CochainComplex (SheafOfModules.{u + 1} Rdeg) ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj G
  have hKterms : ∀ q : ℤ, (K.X q).IsQuasicoherent := by
    intro q
    by_cases hq0 : q = 0
    · subst q
      obtain ⟨e0⟩ := mappingCocone_single_zero_map_X_zero_iso m
      change (F.obj (G.X 0)).IsQuasicoherent
      have e0' : F.obj Ωt ≅ F.obj (G.X 0) := by
        simpa only [Ωt, G, U] using (F.mapIso e0).symm
      exact (SheafOfModules.isQuasicoherent Rdeg).prop_of_iso e0' hΩt
    · by_cases hq1 : q = 1
      · subst q
        obtain ⟨e1⟩ := mappingCocone_single_zero_map_X_one_iso m
        change (F.obj (G.X 1)).IsQuasicoherent
        have e1' : F.obj M ≅ F.obj (G.X 1) := by
          simpa only [G, U] using (F.mapIso e1).symm
        exact (SheafOfModules.isQuasicoherent Rdeg).prop_of_iso e1' hFM
      · have hzero : IsZero (G.X q) := by
          simpa only [G, U] using mappingCocone_single_zero_map_support m q hq0 hq1
        change (F.obj (G.X q)).IsQuasicoherent
        exact qc_zero (Functor.map_isZero F hzero)
  have hKhom : (K.homology i).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Rdeg).prop_of_iso (K.sc i).homologyIsoCokernelLift.symm
      ((SheafOfModules.isQuasicoherent Rdeg).prop_cokernel
        (kernel.lift (K.sc i).g (K.sc i).f (K.sc i).zero) (hKterms _)
        ((SheafOfModules.isQuasicoherent Rdeg).prop_kernel (K.sc i).g
          (hKterms _) (hKterms _)))
  -- Compare the degree-restricted homology on the cone with `K`'s homology.
  obtain ⟨eHom, _⟩ := homology_mapDerivedCategory F i
  let eQ : F.mapDerivedCategory.obj (DerivedCategory.Q.obj G) ≅ DerivedCategory.Q.obj K :=
    (F.mapDerivedCategoryFactors).app G
  let eFromK : (DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} Rdeg) i).obj
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj G)) ≅ K.homology i :=
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} Rdeg) i).mapIso eQ) ≪≫
      (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} Rdeg) i).app K
  have hNG : (F.obj (Htot.obj (DerivedCategory.Q.obj G))).IsQuasicoherent := by
    have hhom : (DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} Rdeg) i).obj
          (F.mapDerivedCategory.obj (DerivedCategory.Q.obj G)) ≅
        F.obj (Htot.obj (DerivedCategory.Q.obj G)) := eHom.app (DerivedCategory.Q.obj G)
    have hiso : K.homology i ≅ F.obj (Htot.obj (DerivedCategory.Q.obj G)) :=
      eFromK.symm ≪≫ hhom
    exact (SheafOfModules.isQuasicoherent Rdeg).prop_of_iso hiso hKhom
  have hfinal : (F.obj (Htot.obj (DerivedCategory.Q.obj
      (smoothRelativeCotangentOnCech h hB hS aS aB k comm)))).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Rdeg).prop_of_iso (F.mapIso eH).symm hNG
  simpa only [F, Htot, U] using hfinal

end LevelwiseQcoh

end HodgeAtoms.Stack
