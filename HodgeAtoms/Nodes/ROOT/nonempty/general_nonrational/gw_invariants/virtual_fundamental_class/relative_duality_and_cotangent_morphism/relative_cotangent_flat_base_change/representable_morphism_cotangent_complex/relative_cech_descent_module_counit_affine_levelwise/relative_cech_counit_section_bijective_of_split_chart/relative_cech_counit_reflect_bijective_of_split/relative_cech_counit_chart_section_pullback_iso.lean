module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_quasicoherent_counit_comparison_at_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf (CechDiagram X hS f hf a)

/-- Section step of descent at a split chart: for a quasi-coherent `N` on the total site, the
pullback along the section `σ` of the chart restriction at `U` of the composite counit at `N`
is an isomorphism. -/
@[blueprint "relative_cech_counit_chart_section_pullback_iso"]
theorem relativeCechCounitChartSectionPullbackIsIso
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N)
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U U0)
    (σ : U0.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 U0.V) :
    IsIso ((spaceModulePullback σ).map
      ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map
        ((modulePullbackCompAdjunction (SmallRing X) (TotalRing X hS f hf a)
          (relativeCotangentAugmentation hS f hf a hX)).counit.app N))) := by
  obtain ⟨α, φ, hsq⟩ :=
    relativeCechQuasicoherentCounitComparisonAtModule hS f hf a hX N hN U0 U p σ hσ
  have hrhs : IsIso ((spaceModulePullback σ).map
        (α.hom.app (((SheafOfModules.pushforward
            (modulePullbackRingMap (relativeCotangentAugmentation hS f hf a hX)) ⋙
          moduleDirectImage { geometric :=
            (relativeCotangentAugmentation hS f hf a hX).geometric, structureMap := 𝟙 _ })).obj N)) ≫
      (((spaceModulePullbackCompIso σ p.liftedMap).symm ≪≫
        spaceModulePullbackCongr hσ ≪≫
        spaceModulePullbackIdIso U0.V).hom.app
        ((restrictChartFunctor hX U0).obj
          (((SheafOfModules.pushforward
              (modulePullbackRingMap (relativeCotangentAugmentation hS f hf a hX)) ⋙
            moduleDirectImage { geometric :=
              (relativeCotangentAugmentation hS f hf a hX).geometric, structureMap := 𝟙 _ })).obj N)))) := by
    infer_instance
  rw [← hsq] at hrhs
  haveI : IsIso φ.hom := inferInstance
  haveI : IsIso ((spaceModulePullback σ).map
      ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map
        ((modulePullbackCompAdjunction (SmallRing X) (TotalRing X hS f hf a)
          (relativeCotangentAugmentation hS f hf a hX)).counit.app N)) ≫ φ.hom) := hrhs
  exact IsIso.of_isIso_comp_right _ φ.hom

end HodgeAtoms.Stack
