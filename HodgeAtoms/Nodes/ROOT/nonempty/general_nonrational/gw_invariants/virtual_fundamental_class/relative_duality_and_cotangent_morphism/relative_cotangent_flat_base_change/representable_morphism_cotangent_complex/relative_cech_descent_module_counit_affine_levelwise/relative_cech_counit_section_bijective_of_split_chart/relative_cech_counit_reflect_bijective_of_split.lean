module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_chart_restriction_iso_of_section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_counit_chart_section_pullback_iso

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

/-- Reflection of bijectivity of the composite counit from R-sections over U0 to the
section at a split lift (U, p), using the section sigma and quasi-coherence of N. -/
@[blueprint "relative_cech_counit_reflect_bijective_of_split"]
theorem relativeCechCounitReflectBijectiveOfSplit
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N)
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U U0)
    (σ : U0.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 U0.V)
    (hRsec : Function.Bijective
      ((((SheafOfModules.pushforward
            (modulePullbackRingMap (relativeCotangentAugmentation hS f hf a hX)) ⋙
          moduleDirectImage
            { geometric := (relativeCotangentAugmentation hS f hf a hX).geometric,
              structureMap := 𝟙 _ }).map
          ((modulePullbackCompAdjunction (SmallRing X) (TotalRing X hS f hf a)
            (relativeCotangentAugmentation hS f hf a hX)).counit.app N)).val.app
        (op U0)).hom)) :
    Function.Bijective
      (((modulePullbackCompAdjunction (SmallRing X) (TotalRing X hS f hf a)
          (relativeCotangentAugmentation hS f hf a hX)).counit.app N).val.app (op U)) := by
  have hc : IsIso ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map
      ((modulePullbackCompAdjunction (SmallRing X) (TotalRing X hS f hf a)
        (relativeCotangentAugmentation hS f hf a hX)).counit.app N)) :=
    relativeCechChartRestrictionIsIsoOfSectionPullback hS f hf a hX _ N hN _ U0 U p σ hσ
      (relativeCechCounitChartSectionPullbackIsIso hS f hf a hX N hN U0 U p σ hσ)
  apply SimplicialSpaceEtaleSite.chartModuleRestriction_bijective_app U
  let ψ := (SimplicialSpaceEtaleSite.chartModuleRestriction U).map
    ((modulePullbackCompAdjunction (SmallRing X) (TotalRing X hS f hf a)
      (relativeCotangentAugmentation hS f hf a hX)).counit.app N)
  have : IsIso ψ := hc
  have : IsIso ((SheafOfModules.forget _).map ψ) := inferInstance
  have : IsIso ψ.val := this
  have : IsIso (ψ.val.app (op (identityChart U.obj.left))) :=
    (inferInstance : IsIso ((PresheafOfModules.evaluation _
      (op (identityChart U.obj.left))).map ψ.val))
  exact ConcreteCategory.bijective_of_isIso (ψ.val.app (op (identityChart U.obj.left)))

end HodgeAtoms.Stack
