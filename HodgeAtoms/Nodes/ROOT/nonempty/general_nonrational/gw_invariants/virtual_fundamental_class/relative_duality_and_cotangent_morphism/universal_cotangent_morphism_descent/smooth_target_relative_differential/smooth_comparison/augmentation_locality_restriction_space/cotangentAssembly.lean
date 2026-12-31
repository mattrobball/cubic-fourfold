module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import StacksFrontier.Cotangent.Spaces.EtaleRestriction
public import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsEtaleLocalization
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpaceYoneda

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_target
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.RelativelyPerfectRepresentedChartStalks
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeStack
import StacksFrontier.AlgebraicGeometry.Stacks.Criteria.RestrictionOfScalarsEtale
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedRestrictModuleAdic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.cotangentComplexBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleToposBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleRingSquare
import StacksFrontier.Cotangent.SheavesOfRings.PullbackCotangentComplex
import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality
import StacksFrontier.Cotangent.SheavesOfRings.InverseImageCotangentComplex
public noncomputable section
namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {B : Scheme.{u}}

/-- Assembly for `augmentationLocality_space_singleCotangent`. -/
theorem spaceEtale_singleCotangent
    {X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSX : Bsite.Contains X)
    (hSS : Bsite.Contains S) :
    ∃ (F : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack X))))
      (hF : F.PreservesZeroMorphisms),
      Nonempty (cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap q :
                StackInGroupoids.Hom (schemeStack X) (schemeStack S))
              (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))) ≅
        (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ F hF
          (ComplexShape.up ℤ)).obj
          (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB
            (Stacks.AlgebraicGeometry.schemeSpaceMap ((Over.homMk (ObjectProperty.homMk q)
              (by exact congrArg ObjectProperty.homMk hr)) :
              Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX ⟶
                Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)))) := by
  obtain ⟨eSrc, eTgt, hsq⟩ := spaceEtale_ringSquare q rX rS hr Bsite hSB hSX hSS
  let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
  let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
    (Stacks.AlgebraicGeometry.schemeSpace
      (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).obj
  let JX := etaleTopology (schemeStack X).toSchPseudofunctor
  let aSp := (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpaceMap ((Over.homMk (ObjectProperty.homMk q)
        (by exact congrArg ObjectProperty.homMk hr)) :
        Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX ⟶
          Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS))).fSharpInverseImage
  let φProj := Sheaf.RingedToposMorphism.structureMap
    (inducedEtaleRingedToposMorphism
      (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))
  -- the functor
  let Fi := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u + 1, u + 1, u + 1, u + 1, u, u}
    JX KX uX (B := Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)))
  let Fr := Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} JX (CategoryTheory.inv eTgt.hom)
  have : Fi.Additive := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules_additive _ _ _
  have : Fr.Additive := inferInstance
  have hFA : (Fi ⋙ Fr).Additive := inferInstance
  have hFZ : (Fi ⋙ Fr).PreservesZeroMorphisms := by
    first
    | exact Functor.preservesZeroMorphisms_of_additive _
    | exact Functor.preservesZeroMorphisms_comp _ _
    | exact (inferInstance : (Fi ⋙ Fr).Additive).toPreservesZeroMorphisms
    | exact ⟨fun X Y => by rw [Functor.comp_map, Functor.map_zero, Functor.map_zero]⟩
  refine ⟨Fi ⋙ Fr, hFZ, ?_⟩
  -- the chain of isomorphisms
  obtain ⟨eBridge⟩ := cotangentCochainComplexOfSheafMap_iso_stacksCotangentComplex φProj
  let s4 := Stacks.CategoryTheory.Sheaf.inverseImageCotangentComplexIso.{u + 1, u + 1, u + 1, u + 1, u, u}
    JX KX uX aSp
  let s3 := Stacks.CategoryTheory.Sheaf.squareCotangentComplexIso.{u + 1, u + 1, u + 1}
    (J := JX) (f := uX.inverseImageRing.map aSp) (f' := φProj) (a := eSrc.hom) (b := eTgt.hom) hsq
  let cu : (Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} JX eTgt.hom ⋙ Fr) ≅ 𝟭 _ :=
    (Stacks.CategoryTheory.Sheaf.targetModulesTransport.{u + 1, u + 1, u + 1} JX (asIso eTgt.hom)).counitIso
  let L := Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u + 1, u + 1} JX φProj
  let Rb := Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} JX eTgt.hom
  let c := ComplexShape.up ℤ
  let i0 : L ≅ ((𝟭 (Stacks.CategoryTheory.Sheaf.targetModules.{u + 1, u + 1, u + 1} JX
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor))).mapHomologicalComplex c).obj L :=
    Iso.refl _
  let i1 := i0 ≪≫ ((NatIso.mapHomologicalComplex cu c).app L).symm
  let i2 : ((Rb ⋙ Fr).mapHomologicalComplex c).obj L ≅ (Fr.mapHomologicalComplex c).obj ((Rb.mapHomologicalComplex c).obj L) :=
    Iso.refl _
  let i3 := (Fr.mapHomologicalComplex c).mapIso s3.symm
  let i4 := (Fr.mapHomologicalComplex c).mapIso s4.symm
  let i5 : (Fr.mapHomologicalComplex c).obj ((Fi.mapHomologicalComplex c).obj
      (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u, u} KX aSp)) ≅
      ((Fi ⋙ Fr).mapHomologicalComplex c).obj
      (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u, u} KX aSp) := Iso.refl _
  exact ⟨eBridge ≪≫ i1 ≪≫ i2 ≪≫ i3 ≪≫ i4 ≪≫ i5⟩

end HodgeAtoms.Stack
