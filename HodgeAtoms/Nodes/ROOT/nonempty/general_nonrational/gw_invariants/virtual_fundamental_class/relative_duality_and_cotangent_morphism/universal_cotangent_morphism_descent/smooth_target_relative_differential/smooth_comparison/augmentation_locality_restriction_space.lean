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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.cotangentAssembly
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {Y B : Scheme.{u}} (p : Y ⟶ B)
local notation "φ" => inducedEtaleRingedToposMorphism
  (HodgeAtoms.schemeStackMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B))
  (schemeStack_isDeligneMumford B) (schemeStack_isDeligneMumford Y)

variable (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)


noncomputable def restrictionSpacePlib {Y B : Scheme.{u}} (p : Y ⟶ B) (V : Y.Opens)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSY : Bsite.Contains Y)
    (hSV : Bsite.Contains V.toScheme) :
    Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p)) ⟶
      Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p) :=
  Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk V.ι) (by rfl))

noncomputable def restrictionSpaceQlib {B : Scheme.{u}} (U : B.Opens)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSU : Bsite.Contains U.toScheme) :
    Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSU U.ι) ⟶
      Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSB (𝟙 B)) :=
  Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk U.ι)
    (by exact congrArg ObjectProperty.homMk (Category.comp_id U.ι)))

noncomputable def restrictionSpaceGlib {Y B : Scheme.{u}} (p : Y ⟶ B)
    (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSV : Bsite.Contains V.toScheme)
    (hSU : Bsite.Contains U.toScheme) :
    Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p)) ⟶
      Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSU U.ι) :=
  Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk (p.resLE U V e))
    (by exact congrArg ObjectProperty.homMk (Scheme.Hom.resLE_comp_ι p e)))

noncomputable def restrictionSpaceFlib {Y B : Scheme.{u}} (p : Y ⟶ B)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSY : Bsite.Contains Y) :
    Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p) ⟶
      Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSB (𝟙 B)) :=
  Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk p)
    (by exact congrArg ObjectProperty.homMk (Category.comp_id p)))


set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The library restriction isomorphisms for the open restriction square: the
étale restriction of the Space cotangent complex is the cotangent complex of the
restricted map (`AlgebraicGeometry.Space.etaleRestrictionCotangentComplexIso`,
Stacks 08VE), and the étale pullback of the Space sheaf of differentials is the
sheaf of differentials of the restricted map
(`AlgebraicGeometry.Space.sheafOfDifferentialsEtaleLocalizationIso`, Stacks 04CU). -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_space.library_isos"]
theorem augmentationLocality_space_libraryIsos
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSY : Bsite.Contains Y)
    (hSV : Bsite.Contains V.toScheme) (hSU : Bsite.Contains U.toScheme)
    (hp : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpacePlib p V Bsite hSB hSY hSV)).hom)
    (hq : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpaceQlib U Bsite hSB hSU)).hom)
    (hsq : (restrictionSpacePlib p V Bsite hSB hSY hSV) ≫ (restrictionSpaceFlib p Bsite hSB hSY) = (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) ≫ (restrictionSpaceQlib U Bsite hSB hSU)) :
    ∃ (αlib : ((Stacks.AlgebraicGeometry.Space.etaleRestrictModules Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV) hp).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj
            (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)) ≅
          Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU))
      (βlib : (Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)) ≅
          Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)),
      αlib = Stacks.AlgebraicGeometry.Space.etaleRestrictionCotangentComplexIso
        Bsite B hSB hp hq hsq ∧
      βlib = Stacks.AlgebraicGeometry.Space.sheafOfDifferentialsEtaleLocalizationIso
        Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY) (restrictionSpacePlib p V Bsite hSB hSY hSV) (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) (restrictionSpaceQlib U Bsite hSB hSU) hp hq hsq :=
  ⟨Stacks.AlgebraicGeometry.Space.etaleRestrictionCotangentComplexIso Bsite B hSB hp hq hsq,
    Stacks.AlgebraicGeometry.Space.sheafOfDifferentialsEtaleLocalizationIso
      Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY) (restrictionSpacePlib p V Bsite hSB hSY hSV) (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) (restrictionSpaceQlib U Bsite hSB hSU) hp hq hsq, rfl, rfl⟩

/-- There is a big fppf site containing `B, Y, V, U` on which the open
restriction square of scheme spaces commutes and its vertical maps are étale. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_space.site_square"]
theorem augmentationLocality_space_siteSquare :
    ∃ (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSY : Bsite.Contains Y)
      (hSV : Bsite.Contains V.toScheme) (hSU : Bsite.Contains U.toScheme)
      (hp : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB
        ((restrictionSpacePlib p V Bsite hSB hSY hSV)).hom)
      (hq : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB
        ((restrictionSpaceQlib U Bsite hSB hSU)).hom),
      (restrictionSpacePlib p V Bsite hSB hSY hSV) ≫ (restrictionSpaceFlib p Bsite hSB hSY) =
        (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) ≫
          (restrictionSpaceQlib U Bsite hSB hSU) := by
  obtain ⟨Bsite, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({B, Y, V.toScheme, U.toScheme} : Set Scheme.{u})
  have hSB : Bsite.Contains B := hB B (by simp)
  have hSY : Bsite.Contains Y := hB Y (by simp)
  have hSV : Bsite.Contains V.toScheme := hB V.toScheme (by simp)
  have hSU : Bsite.Contains U.toScheme := hB U.toScheme (by simp)
  have hetale : ∀ {T₁ T₂ : Stacks.AlgebraicGeometry.BigFppfOver Bsite B hSB}
      (g : T₁ ⟶ T₂)
      [AlgebraicGeometry.IsOpenImmersion
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map g)],
      Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB (Stacks.AlgebraicGeometry.schemeSpaceMap g).hom := by
    intro T₁ T₂ g _
    have h1 : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB (CategoryTheory.yoneda.map g) :=
      Stacks.AlgebraicGeometry.Space.isEtale_yoneda_map_of_isOpenImmersion g
    have h2 := Stacks.AlgebraicGeometry.Space.isEtale_comp_iso Bsite B hSB (CategoryTheory.yoneda.map g)
      (Stacks.AlgebraicGeometry.schemeSpaceIso T₂).symm h1
    rw [Stacks.AlgebraicGeometry.schemeSpaceMap_hom_eq]
    have h3 : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB
        ((Stacks.AlgebraicGeometry.schemeSpaceIso T₁).hom ≫
          (CategoryTheory.yoneda.map g ≫ (Stacks.AlgebraicGeometry.schemeSpaceIso T₂).inv)) := by
      apply Stacks.AlgebraicGeometry.Space.IsEtale.of_iso_comp (Stacks.AlgebraicGeometry.schemeSpaceIso T₁).symm
      simpa using h2
    simpa only [CategoryTheory.Category.assoc] using h3
  refine ⟨Bsite, hSB, hSY, hSV, hSU, ?_, ?_, ?_⟩
  · haveI : AlgebraicGeometry.IsOpenImmersion
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map
          ((Over.homMk (ObjectProperty.homMk V.ι) (by rfl)) :
            Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p) ⟶
              Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)) :=
      inferInstanceAs (AlgebraicGeometry.IsOpenImmersion V.ι)
    show Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpaceMap ((Over.homMk (ObjectProperty.homMk V.ι) (by rfl)) :
        Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p) ⟶
          Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).hom
    exact hetale _
  · haveI : AlgebraicGeometry.IsOpenImmersion
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map
          ((Over.homMk (ObjectProperty.homMk U.ι)
            (by exact congrArg ObjectProperty.homMk (Category.comp_id U.ι))) :
            Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSU U.ι ⟶
              Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSB (𝟙 B))) :=
      inferInstanceAs (AlgebraicGeometry.IsOpenImmersion U.ι)
    show Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpaceMap ((Over.homMk (ObjectProperty.homMk U.ι)
          (by exact congrArg ObjectProperty.homMk (Category.comp_id U.ι))) :
          Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSU U.ι ⟶
            Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSB (𝟙 B))).hom
    exact hetale _
  · have hcomp : ∀ {T₁ T₂ T₃ : Stacks.AlgebraicGeometry.BigFppfOver Bsite B hSB}
        (g : T₁ ⟶ T₂) (h : T₂ ⟶ T₃),
        Stacks.AlgebraicGeometry.schemeSpaceMap g ≫ Stacks.AlgebraicGeometry.schemeSpaceMap h =
          Stacks.AlgebraicGeometry.schemeSpaceMap (g ≫ h) := by
      intro T₁ T₂ T₃ g h
      exact (CategoryTheory.Functor.map_comp
        (Stacks.AlgebraicGeometry.schemeSpaceFunctor Bsite B hSB) g h).symm
    show Stacks.AlgebraicGeometry.schemeSpaceMap _ ≫ Stacks.AlgebraicGeometry.schemeSpaceMap _ =
      Stacks.AlgebraicGeometry.schemeSpaceMap _ ≫ Stacks.AlgebraicGeometry.schemeSpaceMap _
    rw [hcomp, hcomp]
    congr 1
    ext
    simp [Scheme.Hom.resLE_comp_ι]

/-- For a single scheme morphism `q : X ⟶ S` over the base scheme `B`, in a big
fppf site containing `B, X, S`, the project cotangent complex of `q` is identified
with the Space cotangent complex of the represented morphism through a functor
from the universe-lifted small étale module category of the scheme space of `X`. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_space.single_cotangent"]
theorem augmentationLocality_space_singleCotangent
    {X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSX : Bsite.Contains X)
    (hSS : Bsite.Contains S)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack X))))] :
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
  exact spaceEtale_singleCotangent (B := B) q rX rS hr Bsite hSB hSX hSS

/-- For a single scheme morphism `q : X ⟶ S` over the base scheme `B`, in a big
fppf site containing `B, X, S`, the project degree-zero differential sheaf of `q`
is identified with the Space sheaf of differentials of the represented morphism
through a functor from the Space module category of the scheme space of `X`. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_space.single_differentials"]
theorem augmentationLocality_space_singleDifferentials
    {X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSX : Bsite.Contains X)
    (hSS : Bsite.Contains S) :
    ∃ (G : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).obj
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).property ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack X)))),
      Nonempty (Sigma.fst (sheafDifferentialPair.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap q :
                StackInGroupoids.Hom (schemeStack X) (schemeStack S))
              (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)))) ≅
        G.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpaceMap ((Over.homMk (ObjectProperty.homMk q)
            (by exact congrArg ObjectProperty.homMk hr)) :
            Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX ⟶
              Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS)))) := by
  let Ω : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack X))) :=
    Sigma.fst (sheafDifferentialPair.{u + 1}
      (Sheaf.RingedToposMorphism.structureMap
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap q :
            StackInGroupoids.Hom (schemeStack X) (schemeStack S))
          (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))))
  refine ⟨(Functor.const
      (Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).obj
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).property)).obj Ω, ?_⟩
  exact ⟨Iso.refl Ω⟩

/-- Space-side step of `augmentationLocality_space_singleDifferentials`: through
`Space.representedRestrictModule ⋙ normalChartEtaleModule X`, the Space sheaf of
differentials of the represented map is identified with the étale realization of
the Zariski relative differentials of `q`, by
`Space.sheafOfDifferentialsRepresentedIso` and
`Space.representedRestrictModuleAssociateIso`. -/
private theorem augmentationLocality_space_singleDifferentials_spaceIso
    {X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSX : Bsite.Contains X)
    (hSS : Bsite.Contains S) :
    Nonempty ((Stacks.AlgebraicGeometry.Space.representedRestrictModule Bsite B hSB
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX) ⋙
      HodgeAtoms.Stack.normalChartEtaleModule X).obj
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpaceMap ((Over.homMk (ObjectProperty.homMk q)
          (by exact congrArg ObjectProperty.homMk hr)) :
          Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX ⟶
            Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS))) ≅
      (HodgeAtoms.Stack.normalChartEtaleModule X).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q)) :=
  ⟨(Stacks.AlgebraicGeometry.Space.representedRestrictModule Bsite B hSB
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX) ⋙
      HodgeAtoms.Stack.normalChartEtaleModule X).mapIso
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentialsRepresentedIso Bsite B hSB _) ≪≫
    (HodgeAtoms.Stack.normalChartEtaleModule X).mapIso
      (Stacks.AlgebraicGeometry.Space.representedRestrictModuleAssociateIso Bsite B hSB
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q)
        (Stacks.AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentials q))⟩

variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]

/-- Given the comparison functors and identifications for `p` and for its open
restriction `V → U` on a big fppf site whose restriction square commutes with
étale vertical maps, derived pullback to `V` of the images on `Y` is isomorphic
to the images on `V` after étale restriction / module pullback of the Space
objects: for the cotangent complex, and for the differential sheaf in degree
zero. The isomorphisms are built from the source and target restriction
isomorphisms and the library isomorphisms of Tags 08VE and 04CU. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_space.derived_pullback_compat"]
theorem augmentationLocality_space_derivedPullbackCompat
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))]
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSY : Bsite.Contains Y)
    (hSV : Bsite.Contains V.toScheme) (hSU : Bsite.Contains U.toScheme)
    (FY : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))
    (hFY : FY.PreservesZeroMorphisms)
    (FV : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))
    (hFV : FV.PreservesZeroMorphisms)
    (GY : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).property ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))
    (GV : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))).property ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))
    (eY : cotangentCochainComplexOfSheafMap.{u + 1} (Sheaf.RingedToposMorphism.structureMap φ) ≅
      (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FY hFY (ComplexShape.up ℤ)).obj
        (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))
    (eV : cotangentCochainComplexOfSheafMap.{u + 1}
        (Sheaf.RingedToposMorphism.structureMap
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap (p.resLE U V e) :
              StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
            (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme))) ≅
      (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).obj
        (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
    (eYΩ : Sigma.fst (sheafDifferentialPair.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap φ)) ≅
      GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))
    (eVΩ : Sigma.fst (sheafDifferentialPair.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
              (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))) ≅
      GV.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
    (hp : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpacePlib p V Bsite hSB hSY hSV)).hom)
    (hq : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpaceQlib U Bsite hSB hSU)).hom)
    (hsq : (restrictionSpacePlib p V Bsite hSB hSY hSV) ≫ (restrictionSpaceFlib p Bsite hSB hSY) = (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) ≫ (restrictionSpaceQlib U Bsite hSB hSU)) :
    ∃ (cV : (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
        (DerivedCategory.Q.obj
          ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FY hFY (ComplexShape.up ℤ)).obj
            (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))) ≅
      DerivedCategory.Q.obj
        ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).obj
          (((Stacks.AlgebraicGeometry.Space.etaleRestrictModules Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV) hp).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
            (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY))))),
    Nonempty ((dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
          (GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY))))) ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
        (GV.obj ((Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
          (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))))) := by
  obtain ⟨αlib, βlib, -, -⟩ :=
    augmentationLocality_space_libraryIsos (p := p) (U := U) (V := V) (e := e)
      Bsite hSB hSY hSV hSU hp hq hsq
  obtain ⟨αsrc⟩ := smoothEtaleCotangentAugmentation_restrictionSourceIso p
    (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford B) U V e
  obtain ⟨βtgt⟩ := smoothEtaleCotangentAugmentation_restrictionTargetIso p
    (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford B) U V e
    (schemeStack_isDeligneMumford V.toScheme) (schemeStack_isDeligneMumford U.toScheme)
  refine ⟨(dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
          (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).mapIso
      (DerivedCategory.Q.mapIso eY).symm ≪≫ αsrc ≪≫ DerivedCategory.Q.mapIso eV ≪≫
    DerivedCategory.Q.mapIso
      ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV
        (ComplexShape.up ℤ)).mapIso αlib.symm), ⟨?_⟩⟩
  exact (dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
          (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).mapIso
      (DerivedCategory.Q.mapIso ((CochainComplex.singleFunctor _ 0).mapIso eYΩ)).symm ≪≫
    βtgt ≪≫
    DerivedCategory.Q.mapIso ((CochainComplex.singleFunctor _ 0).mapIso eVΩ) ≪≫
    DerivedCategory.Q.mapIso
      ((CochainComplex.singleFunctor _ 0).mapIso (GV.mapIso βlib.symm))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identification of the project cotangent complexes and differential sheaves of
`p` and of its open restriction with the Space cotangent complexes and sheaves of
differentials, through functors from the small étale and Space module categories
of the scheme spaces, compatibly with derived pullback to `V`. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_space.identification"]
theorem augmentationLocality_space_identification
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))] :
    ∃ (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSY : Bsite.Contains Y)
      (hSV : Bsite.Contains V.toScheme) (hSU : Bsite.Contains U.toScheme)
      (FY : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))
      (hFY : FY.PreservesZeroMorphisms)
      (FV : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))
      (hFV : FV.PreservesZeroMorphisms)
      (GY : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).property ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))
      (GV : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))).property ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))
      (eY : cotangentCochainComplexOfSheafMap.{u + 1} (Sheaf.RingedToposMorphism.structureMap φ) ≅
        (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FY hFY (ComplexShape.up ℤ)).obj
          (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))
      (eV : cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
              (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme))) ≅
        (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).obj
          (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
      (eYΩ : Sigma.fst (sheafDifferentialPair.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap φ)) ≅
        GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))
      (eVΩ : Sigma.fst (sheafDifferentialPair.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
                (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))) ≅
        GV.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
      (hp : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpacePlib p V Bsite hSB hSY hSV)).hom)
      (hq : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpaceQlib U Bsite hSB hSU)).hom)
      (hsq : (restrictionSpacePlib p V Bsite hSB hSY hSV) ≫ (restrictionSpaceFlib p Bsite hSB hSY) = (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) ≫ (restrictionSpaceQlib U Bsite hSB hSU))
      (cV : (dmStackDerivedPullback
            (HodgeAtoms.schemeStackMap V.ι :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
          (DerivedCategory.Q.obj
            ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FY hFY (ComplexShape.up ℤ)).obj
              (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))) ≅
        DerivedCategory.Q.obj
          ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).obj
            (((Stacks.AlgebraicGeometry.Space.etaleRestrictModules Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV) hp).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj
              (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY))))),
      Nonempty ((dmStackDerivedPullback
            (HodgeAtoms.schemeStackMap V.ι :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
          (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
            (GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY))))) ≅
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
          (GV.obj ((Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))))) := by
  obtain ⟨Bsite, hSB, hSY, hSV, hSU, hp, hq, hsq⟩ :=
    augmentationLocality_space_siteSquare (p := p) (U := U) (V := V) (e := e)
  obtain ⟨FY, hFY, ⟨eY⟩⟩ := augmentationLocality_space_singleCotangent (B := B) p p (𝟙 B)
    (Category.comp_id p) Bsite hSB hSY hSB
  obtain ⟨FV, hFV, ⟨eV⟩⟩ := augmentationLocality_space_singleCotangent (B := B) (p.resLE U V e)
    (V.ι ≫ p) U.ι (Scheme.Hom.resLE_comp_ι p e) Bsite hSB hSV hSU
  obtain ⟨GY, ⟨eYΩ⟩⟩ := augmentationLocality_space_singleDifferentials (B := B) p p (𝟙 B)
    (Category.comp_id p) Bsite hSB hSY hSB
  obtain ⟨GV, ⟨eVΩ⟩⟩ := augmentationLocality_space_singleDifferentials (B := B) (p.resLE U V e)
    (V.ι ≫ p) U.ι (Scheme.Hom.resLE_comp_ι p e) Bsite hSB hSV hSU
  obtain ⟨cV, ⟨dV⟩⟩ := augmentationLocality_space_derivedPullbackCompat (p := p) (U := U)
    (V := V) (e := e) Bsite hSB hSY hSV hSU FY hFY FV hFV GY GV eY eV eYΩ eVΩ hp hq hsq
  exact ⟨Bsite, hSB, hSY, hSV, hSU, FY, hFY, FV, hFV, GY, GV, eY, eV, eYΩ, eVΩ, hp, hq, hsq,
    cV, ⟨dV⟩⟩

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transported cotangent isomorphism determines a unique differential
pullback comparison for which the transported localization of differentials
commutes with the two augmentations. It is determined on degree-zero cohomology. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_space.augmentation_compatibility"]
theorem augmentationLocality_space_augmentationCompatibility
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))]
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSY : Bsite.Contains Y)
    (hSV : Bsite.Contains V.toScheme) (hSU : Bsite.Contains U.toScheme)
    (FY : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))
    (hFY : FY.PreservesZeroMorphisms)
    (FV : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))
    (hFV : FV.PreservesZeroMorphisms)
    (GY : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).property ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))
    (GV : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))).property ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))
    (eY : cotangentCochainComplexOfSheafMap.{u + 1} (Sheaf.RingedToposMorphism.structureMap φ) ≅
      (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FY hFY (ComplexShape.up ℤ)).obj
        (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))
    (eV : cotangentCochainComplexOfSheafMap.{u + 1}
        (Sheaf.RingedToposMorphism.structureMap
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap (p.resLE U V e) :
              StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
            (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme))) ≅
      (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).obj
        (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
    (eYΩ : Sigma.fst (sheafDifferentialPair.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap φ)) ≅
      GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))
    (eVΩ : Sigma.fst (sheafDifferentialPair.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
              (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))) ≅
      GV.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
    (hp : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpacePlib p V Bsite hSB hSY hSV)).hom)
    (hq : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpaceQlib U Bsite hSB hSU)).hom)
    (hsq : (restrictionSpacePlib p V Bsite hSB hSY hSV) ≫ (restrictionSpaceFlib p Bsite hSB hSY) = (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) ≫ (restrictionSpaceQlib U Bsite hSB hSU))
    (cV : (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
        (DerivedCategory.Q.obj
          ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FY hFY (ComplexShape.up ℤ)).obj
            (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))) ≅
      DerivedCategory.Q.obj
        ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).obj
          (((Stacks.AlgebraicGeometry.Space.etaleRestrictModules Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV) hp).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
            (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))))
    (αlib : ((Stacks.AlgebraicGeometry.Space.etaleRestrictModules Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV) hp).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
          (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)) ≅
        Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU))
    (hαlib : αlib = Stacks.AlgebraicGeometry.Space.etaleRestrictionCotangentComplexIso
      Bsite B hSB hp hq hsq)
    (βlib : (Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
          (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)) ≅
        Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU))
    (hβlib : βlib = Stacks.AlgebraicGeometry.Space.sheafOfDifferentialsEtaleLocalizationIso
      Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY) (restrictionSpacePlib p V Bsite hSB hSY hSV) (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) (restrictionSpaceQlib U Bsite hSB hSU) hp hq hsq)
    (α : (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap φ))) ≅
      DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
        (Sheaf.RingedToposMorphism.structureMap
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap (p.resLE U V e) :
              StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
            (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))))
    (hα : α.hom = (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).map
          (DerivedCategory.Q.map eY.hom) ≫ cV.hom ≫
        DerivedCategory.Q.map
          ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).map αlib.hom) ≫
        DerivedCategory.Q.map eV.inv) :
    ∃! dV : (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
          (GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY))))) ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
        (GV.obj ((Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
          (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY))))),
    ∃ β : (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
          (Sigma.fst (sheafDifferentialPair.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap φ))))) ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
        (Sigma.fst (sheafDifferentialPair.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
              (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))))),
    β.hom = (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).map
          (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map eYΩ.hom)) ≫ dV.hom ≫
        DerivedCategory.Q.map
          ((CochainComplex.singleFunctor _ 0).map (GV.map βlib.hom)) ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map eVΩ.inv) ∧
    α.hom ≫ DerivedCategory.Q.map
        (cotangentDegreeZeroAugmentation_existsUnique
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
              (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))).choose =
      (dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).map
        (DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap φ)).choose) ≫ β.hom := by
  classical
  let F : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (EtaleRing (schemeStack Y)))) ⥤
      DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (EtaleRing (schemeStack V.toScheme)))) :=
    Sheaf.ringedToposTotalLeftPullback
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
        (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme))
  have hS := Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
    (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism
      (HodgeAtoms.schemeStackMap V.ι :
        StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
      (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme))
  obtain ⟨hShift, hTri⟩ := hS.1
  letI : F.CommShift ℤ := hShift
  letI : F.IsTriangulated := hTri
  have hFle : ∀ (m : ℤ)
      (K : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (EtaleRing (schemeStack Y))))),
      K.IsLE m → (F.obj K).IsLE m := hS.2.1
  obtain ⟨cV0, ⟨dV0⟩⟩ :=
    augmentationLocality_space_derivedPullbackCompat (p := p) (U := U) (V := V) (e := e)
      Bsite hSB hSY hSV hSU FY hFY FV hFV GY GV eY eV eYΩ eVΩ hp hq hsq
  have hXge : (F.obj ((DerivedCategory.singleFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y)))) 0).obj
      (GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB
        (restrictionSpaceFlib p Bsite hSB hSY))))).IsGE 0 := by
    haveI : ((DerivedCategory.singleFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme)))) 0).obj
      (GV.obj ((Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB
        (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
        (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB
          (restrictionSpaceFlib p Bsite hSB hSY))))).IsGE 0 := inferInstance
    exact @CategoryTheory.Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _
      DerivedCategory.TStructure.t _ _ dV0.symm 0 this
  let Kp : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (EtaleRing (schemeStack Y)))) :=
    DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
      (Sheaf.RingedToposMorphism.structureMap φ))
  let Kr : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (EtaleRing (schemeStack V.toScheme)))) :=
    DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
      (Sheaf.RingedToposMorphism.structureMap
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap (p.resLE U V e) :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
          (schemeStack_isDeligneMumford U.toScheme)
          (schemeStack_isDeligneMumford V.toScheme))))
  let Ωp : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))) :=
    Sigma.fst (sheafDifferentialPair.{u + 1} (Sheaf.RingedToposMorphism.structureMap φ))
  let Ωr : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))) :=
    Sigma.fst (sheafDifferentialPair.{u + 1}
      (Sheaf.RingedToposMorphism.structureMap
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap (p.resLE U V e) :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
          (schemeStack_isDeligneMumford U.toScheme)
          (schemeStack_isDeligneMumford V.toScheme))))
  let ep : Kp ⟶ (DerivedCategory.singleFunctor _ 0).obj Ωp :=
    DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique
      (Sheaf.RingedToposMorphism.structureMap φ)).choose
  let er : Kr ⟶ (DerivedCategory.singleFunctor _ 0).obj Ωr :=
    DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique
      (Sheaf.RingedToposMorphism.structureMap
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap (p.resLE U V e) :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
          (schemeStack_isDeligneMumford U.toScheme)
          (schemeStack_isDeligneMumford V.toScheme)))).choose
  have hep : IsIso ((DerivedCategory.homologyFunctor _ 0).map ep) :=
    (cotangentDegreeZeroAugmentation_existsUnique
      (Sheaf.RingedToposMorphism.structureMap φ)).choose_spec.2.1
  have her : IsIso ((DerivedCategory.homologyFunctor _ 0).map er) :=
    (cotangentDegreeZeroAugmentation_existsUnique
      (Sheaf.RingedToposMorphism.structureMap
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap (p.resLE U V e) :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
          (schemeStack_isDeligneMumford U.toScheme)
          (schemeStack_isDeligneMumford V.toScheme)))).choose_spec.2.1
  have hKp : Kp.IsLE 0 := qObj_cotangentCochainComplexOfSheafMap_isLE.{u + 1} _
  have hKr : Kr.IsLE 0 := qObj_cotangentCochainComplexOfSheafMap_isLE.{u + 1} _
  exact augmentation_compatibility_core F hFle Kp Kr hKp hKr Ωp Ωr ep er hep her
    (GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB
      (restrictionSpaceFlib p Bsite hSB hSY)))
    (GV.obj ((Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB
      (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB
        (restrictionSpaceFlib p Bsite hSB hSY))))
    (GV.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB
      (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
    eYΩ (GV.mapIso βlib) eVΩ α hXge

/-- Comparison of the project small-étale cotangent augmentation square for an open
restriction `V → U` of `p : Y → B` with the StacksFrontier space-level identifications:
for a big fppf site containing `B, Y, V, U`, the project cotangent complexes and
degree-zero differential sheaves of `p` and of the restricted map are identified with
the `Space.cotangentComplex` and `Space.sheafOfDifferentials` of the scheme spaces of
`p` and of the restricted map, compatibly with derived pullback to `V`, and under
these identifications the augmentation square is the transport of Stacks 08VE
(`Space.etaleRestrictionCotangentComplexIso`) and of the étale localization of
differentials. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_space"]
theorem smoothEtaleCotangentAugmentation_restrictionSpaceComparison
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))] :
    ∃ (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : Bsite.Contains B) (hSY : Bsite.Contains Y)
      (hSV : Bsite.Contains V.toScheme) (hSU : Bsite.Contains U.toScheme)
      (FY : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))
      (hFY : FY.PreservesZeroMorphisms)
      (FV : Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))
      (hFV : FV.PreservesZeroMorphisms)
      (GY : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSY p)).property ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))
      (GV : Stacks.AlgebraicGeometry.Space.Modules Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSV (V.ι ≫ p))).property ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))
      (eY : cotangentCochainComplexOfSheafMap.{u + 1} (Sheaf.RingedToposMorphism.structureMap φ) ≅
        (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FY hFY (ComplexShape.up ℤ)).obj
          (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))
      (eV : cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
              (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme))) ≅
        (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).obj
          (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
      (eYΩ : Sigma.fst (sheafDifferentialPair.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap φ)) ≅
        GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))
      (eVΩ : Sigma.fst (sheafDifferentialPair.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
                (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))) ≅
        GV.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU)))
      (hp : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpacePlib p V Bsite hSB hSY hSV)).hom)
      (hq : Stacks.AlgebraicGeometry.Space.IsEtale Bsite B hSB ((restrictionSpaceQlib U Bsite hSB hSU)).hom)
      (hsq : (restrictionSpacePlib p V Bsite hSB hSY hSV) ≫ (restrictionSpaceFlib p Bsite hSB hSY) = (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) ≫ (restrictionSpaceQlib U Bsite hSB hSU))
      (cV : (dmStackDerivedPullback
            (HodgeAtoms.schemeStackMap V.ι :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
          (DerivedCategory.Q.obj
            ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FY hFY (ComplexShape.up ℤ)).obj
              (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))) ≅
        DerivedCategory.Q.obj
          ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).obj
            (((Stacks.AlgebraicGeometry.Space.etaleRestrictModules Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV) hp).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj
              (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)))))
      (dV : (dmStackDerivedPullback
            (HodgeAtoms.schemeStackMap V.ι :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
          (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
            (GY.obj (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY))))) ≅
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
          (GV.obj ((Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY))))))
      (αlib : ((Stacks.AlgebraicGeometry.Space.etaleRestrictModules Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV) hp).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj
            (Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)) ≅
          Stacks.AlgebraicGeometry.Space.cotangentComplex Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU))
      (hαlib : αlib = Stacks.AlgebraicGeometry.Space.etaleRestrictionCotangentComplexIso
        Bsite B hSB hp hq hsq)
      (βlib : (Stacks.AlgebraicGeometry.Space.modulePullback Bsite B hSB (restrictionSpacePlib p V Bsite hSB hSY hSV)).obj
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY)) ≅
          Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite B hSB (restrictionSpaceGlib p U V e Bsite hSB hSV hSU))
      (hβlib : βlib = Stacks.AlgebraicGeometry.Space.sheafOfDifferentialsEtaleLocalizationIso
        Bsite B hSB (restrictionSpaceFlib p Bsite hSB hSY) (restrictionSpacePlib p V Bsite hSB hSY hSV) (restrictionSpaceGlib p U V e Bsite hSB hSV hSU) (restrictionSpaceQlib U Bsite hSB hSU) hp hq hsq)
      (α : (dmStackDerivedPullback
            (HodgeAtoms.schemeStackMap V.ι :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap φ))) ≅
        DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
              (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))))
      (β : (dmStackDerivedPullback
            (HodgeAtoms.schemeStackMap V.ι :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).obj
          (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
            (Sigma.fst (sheafDifferentialPair.{u + 1}
              (Sheaf.RingedToposMorphism.structureMap φ))))) ≅
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
          (Sigma.fst (sheafDifferentialPair.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
                (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))))))
      (hα : α.hom = (dmStackDerivedPullback
            (HodgeAtoms.schemeStackMap V.ι :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).map
            (DerivedCategory.Q.map eY.hom) ≫ cV.hom ≫
          DerivedCategory.Q.map
            ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV (ComplexShape.up ℤ)).map αlib.hom) ≫
          DerivedCategory.Q.map eV.inv)
      (hβ : β.hom = (dmStackDerivedPullback
            (HodgeAtoms.schemeStackMap V.ι :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).map
            (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map eYΩ.hom)) ≫ dV.hom ≫
          DerivedCategory.Q.map
            ((CochainComplex.singleFunctor _ 0).map (GV.map βlib.hom)) ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map eVΩ.inv)),
      α.hom ≫ DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme)))
                (schemeStack_isDeligneMumford U.toScheme) (schemeStack_isDeligneMumford V.toScheme)))).choose =
        (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).map
          (DerivedCategory.Q.map
            (cotangentDegreeZeroAugmentation_existsUnique
              (Sheaf.RingedToposMorphism.structureMap φ)).choose) ≫ β.hom := by
  obtain ⟨Bsite, hSB, hSY, hSV, hSU, FY, hFY, FV, hFV, GY, GV, eY, eV, eYΩ, eVΩ, hp, hq,
    hsq, cV, _⟩ :=
    augmentationLocality_space_identification (p := p) (U := U) (V := V) (e := e)
  obtain ⟨αlib, βlib, hαlib, hβlib⟩ :=
    augmentationLocality_space_libraryIsos (p := p) (U := U) (V := V) (e := e)
      Bsite hSB hSY hSV hSU hp hq hsq
  set α := (dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).mapIso
      (DerivedCategory.Q.mapIso eY) ≪≫ cV ≪≫
    DerivedCategory.Q.mapIso
      ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV
        (ComplexShape.up ℤ)).mapIso αlib) ≪≫
    (DerivedCategory.Q.mapIso eV).symm with hαdef
  have hα : α.hom = (dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y))
            (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford V.toScheme)).map
        (DerivedCategory.Q.map eY.hom) ≫ cV.hom ≫
      DerivedCategory.Q.map
        ((@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _ FV hFV
          (ComplexShape.up ℤ)).map αlib.hom) ≫
      DerivedCategory.Q.map eV.inv := by
    simp [hαdef]
  obtain ⟨dV, β, hβ, hcomm⟩ :=
    (augmentationLocality_space_augmentationCompatibility (p := p) (U := U) (V := V) (e := e)
      Bsite hSB hSY hSV hSU FY hFY FV hFV GY GV eY eV eYΩ eVΩ hp hq hsq cV
      αlib hαlib βlib hβlib α hα).exists
  exact ⟨Bsite, hSB, hSY, hSV, hSU, FY, hFY, FV, hFV, GY, GV, eY, eV, eYΩ, eVΩ, hp, hq, hsq,
    cV, dV, αlib, hαlib, βlib, hβlib, α, β, hα, hβ, hcomm⟩

end HodgeAtoms.Stack
