module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.relativeCechDegreeAugmentation_ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.degree_restriction

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans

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

/-- Every point of the inverse image of a chart along the level augmentation is the point of the
section pair of a lift. -/
theorem exists_relativeCechDegreeLiftPair_point_eq {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (j : SemiSimplexCategoryᵒᵖ) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject
      (ofAlgSpace ((CechDiagram X hS f hf a).obj j)).toSchPseudofunctor)
    (p : ((inducedEtaleRingedToposMorphism (relativeCechSourceAugmentation hS f hf a j) hX
        (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj j))).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op W)) :
    ∃ l : relativeCechEtaleLift hS f hf a
        ((degreeInclusion (CechDiagram X hS f hf a) j).obj W) V,
      (sectionPairsToEtaleInverseImage hX
        (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj j))
        (relativeCechSourceAugmentation hS f hf a j) V).hom.app (op W)
          (relativeCechDegreeLiftPair hX hS f hf a j V W l) = p := by
  let α := (relativeCechDegreeAugmentationIso hX hS f hf a j).toGeometricIso.alpha
  let h : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) :=
    (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V)
  let G := (relativeCotangentAugmentation hS f hf a hX).geometric.L.obj h
  have ht : (((simplicialDegreeRingedRestriction (CechDiagram X hS f hf a) j).geometric.L.obj
        G).obj.obj (op W)) =
      G.obj.obj (op ((degreeInclusion (CechDiagram X hS f hf a) j).obj W)) := by
    rw [simplicialDegreeRingedRestriction_eq]
    rfl
  let y := cast ht ((α.hom.app h).hom.app (op W) p)
  let l : relativeCechEtaleLift hS f hf a
      ((degreeInclusion (CechDiagram X hS f hf a) j).obj W) V :=
    (relativeCechLiftIdentification hS f hf a hX V).hom.app
      (op ((degreeInclusion (CechDiagram X hS f hf a) j).obj W)) y
  have hl : (relativeCechLiftIdentification hS f hf a hX V).inv.app
      (op ((degreeInclusion (CechDiagram X hS f hf a) j).obj W)) l = y :=
    ConcreteCategory.congr_hom ((relativeCechLiftIdentification hS f hf a hX V).hom_inv_id_app
      (op ((degreeInclusion (CechDiagram X hS f hf a) j).obj W))) y
  refine ⟨l, ?_⟩
  have hα := eq_of_heq ((relativeCechDegreeLiftPair_point hX hS f hf a j V W l).trans
    ((heq_of_eq hl).trans (cast_heq ht _)))
  have hinv := fun z => ConcreteCategory.congr_hom
    (congrArg (fun m => m.hom.app (op W)) (α.hom_inv_id_app h)) z
  exact (hinv _).symm.trans ((congrArg (fun z => (α.inv.app h).hom.app (op W) z) hα).trans
    (hinv p))

/-- The pullback of a module on `X` along the level augmentation of the relative Čech diagram is
the degree restriction of its pullback along the total augmentation, with the value of the
isomorphism on the sections pulled back at lifts. -/
theorem exists_relativeCechAugmentationDegreeModuleIso {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (j : SemiSimplexCategoryᵒᵖ) :
    ∃ A : (modulePullback (SmallRing X)
          (structureSheafCommRing
            (ofAlgSpace ((CechDiagram X hS f hf a).obj j)).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (relativeCechSourceAugmentation hS f hf a j) hX
            (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj j)))).obj M ≅
        (degreeModuleRestriction (CechDiagram X hS f hf a) j).obj
          ((modulePullback (SmallRing X) (TotalRing X hS f hf a)
            (relativeCotangentAugmentation hS f hf a hX)).obj M),
      ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject
          (ofAlgSpace ((CechDiagram X hS f hf a).obj j)).toSchPseudofunctor)
        (l : relativeCechEtaleLift hS f hf a
          ((degreeInclusion (CechDiagram X hS f hf a) j).obj W) V)
        (m : M.val.obj (op V)),
        (A.hom.val.app (op W)).hom
            (modulePullbackPointValue
              (inducedEtaleRingedToposMorphism (relativeCechSourceAugmentation hS f hf a j) hX
                (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj j))) M
              ((sectionPairsToEtaleInverseImage hX
                (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj j))
                (relativeCechSourceAugmentation hS f hf a j) V).hom.app (op W)
                (relativeCechDegreeLiftPair hX hS f hf a j V W l)) m) =
          (((eqToIso (degreeModuleRestriction_eq (CechDiagram X hS f hf a) j)).app
              ((modulePullback (SmallRing X) (TotalRing X hS f hf a)
                (relativeCotangentAugmentation hS f hf a hX)).obj M)).inv.val.app (op W)).hom
            (modulePullbackPointValue (relativeCotangentAugmentation hS f hf a hX) M
              ((relativeCechLiftIdentification hS f hf a hX V).inv.app
                (op ((degreeInclusion (CechDiagram X hS f hf a) j).obj W)) l) m) := by
  obtain ⟨e, he, hθ⟩ := exists_simplicialDegreeRestrictionPullbackIso (CechDiagram X hS f hf a) j
  obtain ⟨θ, hθv⟩ := hθ ((modulePullback (SmallRing X) (TotalRing X hS f hf a)
    (relativeCotangentAugmentation hS f hf a hX)).obj M)
  refine ⟨(modulePullbackTwoIso (relativeCechDegreeAugmentationIso hX hS f hf a j)).app M ≪≫
    (modulePullbackCompIso (relativeCotangentAugmentation hS f hf a hX)
      (simplicialDegreeRingedRestriction (CechDiagram X hS f hf a) j)).app M ≪≫ θ,
    fun V W l m => ?_⟩
  have hpt := eq_of_heq ((relativeCechDegreeLiftPair_point hX hS f hf a j V W l).trans
    (he _ W ((relativeCechLiftIdentification hS f hf a hX V).inv.app
      (op ((degreeInclusion (CechDiagram X hS f hf a) j).obj W)) l)).symm)
  have h1 := modulePullbackPointValue_twoIso
    (relativeCechDegreeAugmentationIso hX hS f hf a j) M
    ((sectionPairsToEtaleInverseImage hX
      (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj j))
      (relativeCechSourceAugmentation hS f hf a j) V).hom.app (op W)
      (relativeCechDegreeLiftPair hX hS f hf a j V W l)) m
  rw [hpt] at h1
  have h2 := modulePullbackPointValue_compIso (relativeCotangentAugmentation hS f hf a hX)
    (simplicialDegreeRingedRestriction (CechDiagram X hS f hf a) j) M
    ((relativeCechLiftIdentification hS f hf a hX V).inv.app
      (op ((degreeInclusion (CechDiagram X hS f hf a) j).obj W)) l) (e W) m
  exact (congrArg (fun z => (θ.hom.val.app (op W)).hom
    ((((modulePullbackCompIso (relativeCotangentAugmentation hS f hf a hX)
      (simplicialDegreeRingedRestriction (CechDiagram X hS f hf a) j)).hom.app M).val.app
      (op W)).hom z)) h1).trans
    ((congrArg (fun z => (θ.hom.val.app (op W)).hom z) h2).trans (hθv W _))

end HodgeAtoms.Stack
