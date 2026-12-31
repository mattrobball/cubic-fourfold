module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.degreeRestriction_module_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_locality_levelwise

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

/-- Levelwise degree-zero descent along the smooth Čech augmentation, counit form at a single
level: for every index `n` and every étale object `V` of the `n`-th level algebraic space, the
section map of the ordinary module counit at the corresponding object of the total site is an
isomorphism, for every quasi-coherent module sheaf `N` on the total site. -/
@[blueprint "relative_cech_descent_module_counit_levelwise"]
theorem relativeCechDescentModuleCounitLevelwise
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    ∀ (n : SemiSimplexCategoryᵒᵖ)
      (V : AlgebraicSpaceEtaleObject
        (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor),
      IsIso (((modulePullbackDirectImageAdjunction (SmallRing X)
        (TotalRing X hS f hf a) ε).counit.app N).val.app
          (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj V))) := by
  refine fun n V => ?_
  have hcomp : IsIso (((modulePullbackCompAdjunction (SmallRing X)
      (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N).val.app
        (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj V))) :=
    relativeCechDescentModuleCounitLocalityLevelwise hS f hf a hX N n V
      (fun W hW _ =>
        relativeCechDescentModuleCounitAffineLevelwise hS f hf a hX N hN n W hW)
  have heq : (modulePullbackDirectImageAdjunction (SmallRing X)
        (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N =
      (modulePullback (SmallRing X) (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).map
          (eqToHom (modulePullbackDirectImageComparisonObj (relativeCotangentAugmentation hS f hf a hX) N).symm) ≫
        (modulePullbackCompAdjunction (SmallRing X)
          (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N :=
    modulePullbackDirectImageCounitApp_eq (SmallRing X) (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX) N
  haveI : IsIso ((modulePullback (SmallRing X) (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).map
      (eqToHom (modulePullbackDirectImageComparisonObj (relativeCotangentAugmentation hS f hf a hX) N).symm)) :=
    Functor.map_isIso _ _
  haveI : IsIso (((modulePullback (SmallRing X) (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).map
      (eqToHom (modulePullbackDirectImageComparisonObj (relativeCotangentAugmentation hS f hf a hX) N).symm)).val.app
        (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj V))) := by
    haveI : IsIso ((modulePullback (SmallRing X) (TotalRing X hS f hf a)
        (relativeCotangentAugmentation hS f hf a hX)).map
        (eqToHom (modulePullbackDirectImageComparisonObj
          (relativeCotangentAugmentation hS f hf a hX) N).symm)).val :=
      Functor.map_isIso (SheafOfModules.forget _) _
    rw [← PresheafOfModules.evaluation_map]
    exact Functor.map_isIso _ _
  rw [heq]
  have happ : (((modulePullback (SmallRing X) (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).map
          (eqToHom (modulePullbackDirectImageComparisonObj (relativeCotangentAugmentation hS f hf a hX) N).symm) ≫
        (modulePullbackCompAdjunction (SmallRing X)
          (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N).val.app
        (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj V))) =
      ((modulePullback (SmallRing X) (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).map
          (eqToHom (modulePullbackDirectImageComparisonObj (relativeCotangentAugmentation hS f hf a hX) N).symm)).val.app
          (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj V)) ≫
        ((modulePullbackCompAdjunction (SmallRing X)
          (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N).val.app
          (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj V)) :=
    rfl
  rw [happ]
  haveI := hcomp
  infer_instance

end HodgeAtoms.Stack
