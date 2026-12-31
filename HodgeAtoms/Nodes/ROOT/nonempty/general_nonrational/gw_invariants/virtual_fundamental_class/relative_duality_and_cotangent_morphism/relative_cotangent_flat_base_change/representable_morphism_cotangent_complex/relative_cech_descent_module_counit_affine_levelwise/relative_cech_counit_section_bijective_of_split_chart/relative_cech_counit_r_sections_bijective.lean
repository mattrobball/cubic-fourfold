module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj_public.modulePullbackDirectImageComparisonObj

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

/-- The right adjoint of the composite adjunction sends the counit at N to a map that is
bijective on sections over every étale chart of X (unit iso + triangle). -/
@[blueprint "relative_cech_counit_r_sections_bijective"]
theorem relativeCechCounitRSectionsBijective
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)) :
    Function.Bijective
      ((((SheafOfModules.pushforward
            (modulePullbackRingMap (relativeCotangentAugmentation hS f hf a hX)) ⋙
          moduleDirectImage
            { geometric := (relativeCotangentAugmentation hS f hf a hX).geometric,
              structureMap := 𝟙 _ }).map
          ((modulePullbackCompAdjunction (SmallRing X) (TotalRing X hS f hf a)
            (relativeCotangentAugmentation hS f hf a hX)).counit.app N)).val.app
        (op U0)).hom) := by
  set ε := relativeCotangentAugmentation hS f hf a hX with hε
  set adj := modulePullbackCompAdjunction (SmallRing X) (TotalRing X hS f hf a) ε with hadj
  set M := (SheafOfModules.pushforward (modulePullbackRingMap ε) ⋙
    moduleDirectImage { geometric := ε.geometric, structureMap := 𝟙 _ }).obj N with hM
  have hunit : IsIso (adj.unit.app M) := by
    have hdirect : IsIso ((modulePullbackDirectImageAdjunction (SmallRing X)
        (TotalRing X hS f hf a) ε).unit.app M) :=
      relativeCechDescentModuleUnitIso hS f hf a hX _
    have hdirect2 : IsIso (modulePullbackDirectImageUnitApp (SmallRing X)
        (TotalRing X hS f hf a) ε M) := hdirect
    have heq := modulePullbackDirectImageUnitApp_eq (SmallRing X)
      (TotalRing X hS f hf a) ε M
    rw [heq] at hdirect2
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      (adj.unit.app M)
      (eqToHom (modulePullbackDirectImageComparisonObj ε
        ((modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj M)))
      inferInstance hdirect2
  have hRmap : IsIso ((SheafOfModules.pushforward (modulePullbackRingMap ε) ⋙
      moduleDirectImage { geometric := ε.geometric, structureMap := 𝟙 _ }).map
        (adj.counit.app N)) := by
    have hcomp : IsIso (adj.unit.app M ≫
        (SheafOfModules.pushforward (modulePullbackRingMap ε) ⋙
          moduleDirectImage { geometric := ε.geometric, structureMap := 𝟙 _ }).map
          (adj.counit.app N)) := by
      rw [adj.right_triangle_components]
      infer_instance
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
      (adj.unit.app M)
      ((SheafOfModules.pushforward (modulePullbackRingMap ε) ⋙
        moduleDirectImage { geometric := ε.geometric, structureMap := 𝟙 _ }).map
          (adj.counit.app N))
      hunit hcomp
  let ψ := (SheafOfModules.pushforward (modulePullbackRingMap ε) ⋙
    moduleDirectImage { geometric := ε.geometric, structureMap := 𝟙 _ }).map
      (adj.counit.app N)
  haveI := hRmap
  haveI : IsIso ((SheafOfModules.forget _).map ψ) := inferInstance
  haveI : IsIso ψ.val := this
  haveI : IsIso (ψ.val.app (op U0)) :=
    (inferInstance : IsIso ((PresheafOfModules.evaluation _ (op U0)).map ψ.val))
  exact ConcreteCategory.bijective_of_isIso (ψ.val.app (op U0))

end HodgeAtoms.Stack
