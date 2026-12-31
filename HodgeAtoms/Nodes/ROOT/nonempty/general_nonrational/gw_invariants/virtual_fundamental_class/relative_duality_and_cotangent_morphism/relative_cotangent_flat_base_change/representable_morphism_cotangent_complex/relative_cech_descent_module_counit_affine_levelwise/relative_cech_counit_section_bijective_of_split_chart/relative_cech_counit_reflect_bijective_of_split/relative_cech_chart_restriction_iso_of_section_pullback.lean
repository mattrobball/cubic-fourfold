module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_chart_cartesian_lift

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

/-- Cocycle step of descent at a split chart: for a module `M` on `X`, a quasi-coherent `N` on
the total site and a morphism `φ : L M ⟶ N`, if the pullback along the section `σ` of the chart
restriction of `φ` at `U` is an isomorphism, then so is the chart restriction of `φ` at `U`. -/
@[blueprint "relative_cech_chart_restriction_iso_of_section_pullback"]
theorem relativeCechChartRestrictionIsIsoOfSectionPullback
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N)
    (φ : (modulePullback (SmallRing X) (TotalRing X hS f hf a)
      (relativeCotangentAugmentation hS f hf a hX)).obj M ⟶ N)
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U U0)
    (σ : U0.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 U0.V)
    (h : IsIso ((spaceModulePullback σ).map
      ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ))) :
    IsIso ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ) := by
  obtain ⟨α, hα⟩ := relativeCechChartCartesianLift hS f hf a hX U0 U p σ hσ
  have he := hα φ (Or.inr ⟨M, rfl⟩) (Or.inl hN)
  haveI := h
  have hcomp : IsIso ((α _ (Or.inr ⟨M, rfl⟩)).hom ≫
      (SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ) := by
    rw [he]
    infer_instance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (α _ (Or.inr ⟨M, rfl⟩)).hom
    ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ) _ hcomp

end HodgeAtoms.Stack
