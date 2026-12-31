module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionStructureMapCompat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentComplexSiteTransportIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentComplexPushforwardDerivedIso
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactCocontinuous
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionCotangentHomology

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "DiagramX" X:max hX:max a:max =>
  representedSmoothCech X (IsDeligneMumford.isAlgebraicStack hX) a

local notation "DiagramS" S:max hS:max a:max =>
  representedSmoothCech S hS a

local notation "CechSheaf" X:max hX:max a:max =>
  SimplicialSpaceEtaleSite.structureSheaf (DiagramX X hX a)

local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (CechSheaf X hX a)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Degree identification for the total cotangent homology: on one semisimplicial
degree `k`, the `k`-th component of the total-site cotangent homology is the
degreewise cotangent homology of the level map `d_k`.  This is the one-degree
shadow of the cartesian property; it does not mention face maps. -/
@[blueprint "relative_dm_cotangent_total_homology_cartesian_degree"]
theorem relativeDmCotangentTotal_homology_degree
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX A.source))]
    (i : ℤ) (k : SemiSimplexCategoryᵒᵖ)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing
        (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)))] :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let N := (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
      (ringedToposCotangentComplex.{u + 1} (Ringed d))
    let dk : (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor ⟶
        (ofAlgSpace ((DiagramS S hS A.base).obj k)).toSchPseudofunctor := SpaceMap (d.app k)
    let Fcomp : ∀ k : SemiSimplexCategoryᵒᵖ,
        SheafOfModules.{u + 1} (ringCatSheaf
          (structureSheafCommRing
            (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)) :=
      fun k =>
        letI : (SimplicialSpaceEtaleSite.degreeInclusion (DiagramX X hX A.source) k).IsContinuous
            (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            (SimplicialSpaceEtaleSite.topology (DiagramX X hX A.source)) :=
          ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
            (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf _ k H)⟩
        let Sdeg : Sheaf (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            CommRingCat.{u + 1} :=
          structureSheafCommRing (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor
        let Rtot : Sheaf (SimplicialSpaceEtaleSite.topology (DiagramX X hX A.source))
            CommRingCat.{u + 1} :=
          SimplicialSpaceEtaleSite.structureSheaf (DiagramX X hX A.source)
        let Sp : Sheaf (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            CommRingCat.{u + 1} :=
          ((SimplicialSpaceEtaleSite.degreeInclusion (DiagramX X hX A.source) k).sheafPushforwardContinuous
            CommRingCat.{u + 1}
            (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            (SimplicialSpaceEtaleSite.topology (DiagramX X hX A.source))).obj Rtot
        let φk : ringCatSheaf Sdeg ⟶
            ((SimplicialSpaceEtaleSite.degreeInclusion (DiagramX X hX A.source) k).sheafPushforwardContinuous
              RingCat.{u + 1}
              (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
              (SimplicialSpaceEtaleSite.topology (DiagramX X hX A.source))).obj (ringCatSheaf Rtot) :=
          (sheafCompose (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
            (⟨(simplicialDegreeStructureSheafIso k).hom⟩ : Sdeg ⟶ Sp)
        (SheafOfModules.pushforward φk).obj N
    Nonempty (Fcomp k ≅
      (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (ringedToposCotangentComplex.{u + 1}
          (inducedEtaleRingedToposMorphism dk
            (algebraicSpace_isDeligneMumford _)
            (algebraicSpace_isDeligneMumford _))))  := by
  intro cellF d N dk Fcomp
  exact simplicialDegreeRestrictionCotangentHomologyIso d k i

end HodgeAtoms.Stack
