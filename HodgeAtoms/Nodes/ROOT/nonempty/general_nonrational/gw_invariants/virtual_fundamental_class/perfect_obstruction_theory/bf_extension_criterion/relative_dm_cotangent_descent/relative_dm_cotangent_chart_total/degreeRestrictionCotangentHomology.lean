module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionStructureMapCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentComplexPushforwardDerivedIso
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactCocontinuous
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- The homology sheaf of a semisimplicial cotangent complex restricts to the
homology sheaf of the cotangent complex in each degree. -/
@[blueprint "simplicial_degree_restriction_cotangent_homology_iso"]
theorem simplicialDegreeRestrictionCotangentHomologyIso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf X)))]
    (n : SemiSimplexCategoryᵒᵖ)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (X.obj n)).toSchPseudofunctor)))]
    (i : ℤ) :
    let F := SimplicialSpaceEtaleSite.degreeInclusion X n
    let J := SimplicialSpaceEtaleSite.topology X
    let Ktop := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor
    letI : F.IsContinuous Ktop J :=
      ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
        (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n H)⟩
    let Sdeg : Sheaf Ktop CommRingCat.{u + 1} :=
      structureSheafCommRing (ofAlgSpace (X.obj n)).toSchPseudofunctor
    let Rtot : Sheaf J CommRingCat.{u + 1} :=
      SimplicialSpaceEtaleSite.structureSheaf X
    let Sp : Sheaf Ktop CommRingCat.{u + 1} :=
      (F.sheafPushforwardContinuous CommRingCat.{u + 1} Ktop J).obj Rtot
    let φk : ringCatSheaf Sdeg ⟶
        (F.sheafPushforwardContinuous RingCat.{u + 1} Ktop J).obj (ringCatSheaf Rtot) :=
      (sheafCompose Ktop (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (⟨(simplicialDegreeStructureSheafIso (X := X) n).hom⟩ : Sdeg ⟶ Sp)
    let restr : SheafOfModules.{u + 1} (ringCatSheaf Rtot) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf Sdeg) :=
      SheafOfModules.pushforward φk
    let dk : (ofAlgSpace (X.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (Y.obj n)).toSchPseudofunctor := SpaceMap (a.app n)
    let Rn := inducedEtaleRingedToposMorphism dk
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))
    Nonempty (restr.obj ((HomologicalComplexUpToQuasiIso.homologyFunctor _
        (ComplexShape.up ℤ) i).obj (ringedToposCotangentComplex.{u + 1} (Ringed a))) ≅
      (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (ringedToposCotangentComplex.{u + 1} Rn)) := by
  dsimp only
  let F := SimplicialSpaceEtaleSite.degreeInclusion X n
  let J := SimplicialSpaceEtaleSite.topology X
  let Ktop := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor
  have hcont : F.IsContinuous Ktop J :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n H)⟩
  have hcocont : F.IsCocontinuous Ktop J :=
    degreeInclusion_isCocontinuous X n
  let Sdeg : Sheaf Ktop CommRingCat.{u + 1} :=
    structureSheafCommRing (ofAlgSpace (X.obj n)).toSchPseudofunctor
  let Rtot : Sheaf J CommRingCat.{u + 1} :=
    SimplicialSpaceEtaleSite.structureSheaf X
  let Sp : Sheaf Ktop CommRingCat.{u + 1} :=
    (F.sheafPushforwardContinuous CommRingCat.{u + 1} Ktop J).obj Rtot
  let φk : ringCatSheaf Sdeg ⟶
      (F.sheafPushforwardContinuous RingCat.{u + 1} Ktop J).obj (ringCatSheaf Rtot) :=
    (sheafCompose Ktop (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      (⟨(simplicialDegreeStructureSheafIso (X := X) n).hom⟩ : Sdeg ⟶ Sp)
  let restr : SheafOfModules.{u + 1} (ringCatSheaf Rtot) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf Sdeg) :=
    SheafOfModules.pushforward φk
  let B := SimplicialSpaceEtaleSite.structureSheaf X
  let B' := structureSheafCommRing (ofAlgSpace (X.obj n)).toSchPseudofunctor
  let βiso : Sp ≅ Sdeg :=
    { hom := ⟨(simplicialDegreeStructureSheafIso (X := X) n).inv⟩
      inv := ⟨(simplicialDegreeStructureSheafIso (X := X) n).hom⟩
      hom_inv_id := by
        apply Sheaf.hom_ext
        exact (simplicialDegreeStructureSheafIso (X := X) n).inv_hom_id
      inv_hom_id := by
        apply Sheaf.hom_ext
        exact (simplicialDegreeStructureSheafIso (X := X) n).hom_inv_id }
  let Ra := Ringed a
  let A := (Sheaf.ringedInverseImage Ra.geometric).obj
    (SimplicialSpaceEtaleSite.structureSheaf Y)
  let φ : A ⟶ B := Ra.structureMap
  let dk : (ofAlgSpace (X.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (Y.obj n)).toSchPseudofunctor := SpaceMap (a.app n)
  let Rn := inducedEtaleRingedToposMorphism dk
    (algebraicSpace_isDeligneMumford (Y.obj n))
    (algebraicSpace_isDeligneMumford (X.obj n))
  let A' := (Sheaf.ringedInverseImage Rn.geometric).obj
    (structureSheafCommRing (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
  let φ' : A' ⟶ B' := Rn.structureMap
  have hcompat := degreeRestriction_structureMap_compat a n
  dsimp only at hcompat
  obtain ⟨αiso, hcomm⟩ := hcompat
  have hexact : CategoryTheory.exactFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf Rtot))
      (SheafOfModules.{u + 1} (ringCatSheaf Sdeg)) restr :=
    Stacks.SheafOfModules.exactFunctor_pushforward_of_isCocontinuous.{u + 1, u + 1, u + 1, u + 1,
      u + 1, u + 1} F φk
  have : CategoryTheory.Limits.PreservesFiniteColimits restr :=
    CategoryTheory.exactFunctor.preservesFiniteColimits hexact
  have : CategoryTheory.Limits.PreservesFiniteLimits restr :=
    CategoryTheory.exactFunctor.preservesFiniteLimits hexact
  have : restr.PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : restr.Additive :=
    CategoryTheory.Functor.additive_of_preserves_binary_products restr
  obtain ⟨hDer⟩ : Nonempty (restr.mapDerivedCategory.obj (ringedToposCotangentComplex.{u + 1} Ra) ≅
      ringedToposCotangentComplex.{u + 1} Rn) :=
    cotangentCochainComplexOfSheafMap_pushforwardDerivedIso (B := B) (B' := B')
      F φ φ' αiso βiso hcomm
  obtain ⟨eH, _⟩ := homology_mapDerivedCategory restr i
  exact ⟨(eH.app _).symm.trans ((HomologicalComplexUpToQuasiIso.homologyFunctor _
    (ComplexShape.up ℤ) i).mapIso hDer)⟩

end HodgeAtoms.Stack
