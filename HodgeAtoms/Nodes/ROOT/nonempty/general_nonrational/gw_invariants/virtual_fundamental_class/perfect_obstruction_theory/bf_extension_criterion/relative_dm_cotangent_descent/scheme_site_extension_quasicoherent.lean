module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_site_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_site_extension
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSite
import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleModuleQuasicoherent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalTypesToposPullback
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceExtensions
import StacksFrontier.AlgebraicGeometry.Constructions.GradedAlgebraToAlgebraSheaf
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import StacksFrontier.CategoryTheory.Sites.Pretopology.AsSmallSite
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.QcComparisonSituation
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposRingImageComposition
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackModulesDescent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackModulesOfIsoStructureMap
import StacksFrontier.Cotangent.SheavesOfRings.InverseImageDerivationTransport
import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality
import StacksFrontier.AlgebraicGeometry.Topologies.SiteEquivalenceTensorAnyUniverse
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleTypesUnderEquivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposEquivalence
import StacksFrontier.CategoryTheory.Sites.MorphismOfSites.MorphismDefs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModulesHomEq
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.StructureSharpRestrictEqInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_site_extension.api
import StacksFrontier.AlgebraicGeometry.Stacks.FlatFppfRinged
import StacksFrontier.Cotangent.SheavesOfRings.BaseChangedCotangentTowerIso
import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoiRing
import StacksFrontier.Topology.Simplicial.QcComparisonSquare
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorStep1CompositionLaw
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModelLinear
import StacksFrontier.AlgebraicGeometry.Constructions.CommRingSheafLiftIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleRingSquare

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u
universe u₁ v₁ w₁

set_option backward.isDefEq.respectTransparency false in
/-- The extension of modules from the small etale site of the scheme space to the etale site
of the scheme stack, applied to the universe lift of a quasi-coherent module, is quasi-coherent. -/
@[blueprint "scheme_site_extension_quasicoherent"]
theorem schemeSiteExtensionFunctor_liftModule_isQuasicoherent {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B V hV
      (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
      (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)
    (hM : Stacks.SheafOfModules.IsQuasicoherentOnSite M) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor))
      ((schemeSiteExtensionFunctor t B hV hW).obj
        ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
            (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M)) := by
  haveI : Stacks.SheafOfModules.IsQuasicoherentOnSite M := hM
  have hL : Stacks.SheafOfModules.IsQuasicoherentOnSite
      ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M) := by
    rw [Stacks.SheafOfModules.CoherentLift.liftModuleFunctor_obj]
    exact Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_liftModule B V hV _ M
  let Yring : Stacks.AlgebraicGeometry.RingedSite :=
    Stacks.SheafOfModules.CoherentLift.liftRingedSite
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)
  let Xring : Stacks.AlgebraicGeometry.RingedSite :=
    { C := AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor
      J := etaleTopology (schemeStack W).toSchPseudofunctor
      O := structureSheafCommRing (schemeStack W).toSchPseudofunctor }
  let e : CategoryTheory.AsSmall.{u + 1}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B V hV
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj) ≌
      Stacks.AlgebraicGeometry.Space.SmallEtale B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj :=
    CategoryTheory.AsSmall.equiv.symm
  let J' : GrothendieckTopology (CategoryTheory.AsSmall.{u + 1}
      (Stacks.AlgebraicGeometry.Space.SmallEtale B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj)) :=
    CategoryTheory.AsSmall.down.restrictedTopology
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj)
  haveI : CategoryTheory.AsSmall.down.IsDenseSubsite
      (CategoryTheory.AsSmall.down.restrictedTopology
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj) := by
    have h := Stacks.CategoryTheory.AsSmall.isDenseSubsite_down
      (P := (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj).toPrecoverage)
    rw [Stacks.CategoryTheory.GrothendieckTopology.toPrecoverage_toGrothendieck] at h
    exact h
  haveI : CategoryTheory.AsSmall.up.IsDenseSubsite
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj)
      (CategoryTheory.AsSmall.down.restrictedTopology
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj)) := by
    rw [CategoryTheory.Functor.restrictedTopology_eq_inducedTopology]
    exact Stacks.CategoryTheory.AsSmall.isDenseSubsite_up_inducedTopology _
  haveI hc1 : CategoryTheory.AsSmall.down.IsContinuous J'
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj) :=
    inferInstance
  haveI hc2 : CategoryTheory.AsSmall.up.IsContinuous
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj) J' :=
    inferInstance
  haveI hc1' : e.functor.IsContinuous J' Yring.J := hc1
  haveI hc2' : e.inverse.IsContinuous Yring.J J' := hc2
  haveI hdens' : e.inverse.IsDenseSubsite Yring.J J' := by
    have heq : J' = CategoryTheory.AsSmall.down.inducedTopology
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj) :=
      CategoryTheory.Functor.restrictedTopology_eq_inducedTopology
    rw [heq]
    exact Stacks.CategoryTheory.AsSmall.isDenseSubsite_up_inducedTopology _
  haveI : Stacks.SheafOfModules.IsQuasicoherentOnSite
      ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M) := hL
  have hL' : Stacks.SheafOfModules.IsQuasicoherentOnSite
      ((SheafOfModules.pushforward (𝟙 (Stacks.SheafOfModules.reindexRing J' e
        (Stacks.SheafOfModules.Tensor.ringSheaf Yring.O)))).obj
        ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
            (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M)) :=
    Stacks.SheafOfModules.isQuasicoherentOnSite_reindex_ofUniv e _ _
  haveI : Stacks.IsMorphismOfSites.{u + 1} e.inverse Yring.J J' :=
    { hasExactLeftAdjoint := ⟨e.functor.sheafPushforwardContinuous (Type (u + 1)) J' Yring.J,
      ⟨Adjunction.sheafPushforwardContinuous e.toAdjunction J' Yring.J⟩, inferInstance⟩ }
  let Y' : Stacks.AlgebraicGeometry.RingedSite :=
    Stacks.SheafOfModules.reindexRingedSiteAnyUniverse J' e Yring.O
  let φtt : Stacks.MorphismOfTopoi (Sheaf (etaleTopology (schemeStack W).toSchPseudofunctor) (Type (u + 1)))
      (Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj)
        (Type (u + 1))) :=
    spaceEtaleToStackToposHom t B hV hW
  let θ : Stacks.AlgebraicGeometry.RingedToposHom Y' Yring :=
    (Stacks.SheafOfModules.reindexRingedSiteHomAnyUniverse J' e Yring.O).toRingedToposHom
  haveI : θ.toToposHom.pushforward.IsEquivalence := by
    rw [show θ.toToposHom.pushforward =
      e.inverse.sheafPushforwardContinuous (Type (u + 1)) Yring.J J' from rfl]
    infer_instance
  haveI : IsIso θ.fSharp := by
    haveI h1 : IsIso (Stacks.SheafOfModules.reindexBackSharpCommAnyUniverse J' e Yring.O) := by
      have h2 : IsIso ((sheafToPresheaf Yring.J CommRingCat.{u + 1}).map
          (Stacks.SheafOfModules.reindexBackSharpCommAnyUniverse J' e Yring.O)) :=
        (Functor.isoWhiskerRight (NatIso.op e.counitIso) Yring.O.obj).isIso_hom
      exact isIso_of_fully_faithful (sheafToPresheaf Yring.J CommRingCat.{u + 1}) _
    exact IsIso.comp_isIso' h1 inferInstance
  let ψ : Stacks.AlgebraicGeometry.RingedToposHom Yring Y' := θ.inverse
  let φ'' : Stacks.AlgebraicGeometry.RingedToposHom Xring Yring :=
    { toToposHom := φtt
      fSharp := (spaceEtaleStructureSheafIso t B hV hW).hom }
  let φ' : Stacks.AlgebraicGeometry.RingedToposHom Xring Y' := Stacks.AlgebraicGeometry.RingedToposHom.comp.{u + 1, u + 1, u + 1, u, u + 1, u + 1, u + 1, u + 1, u + 1} ψ φ''
  have hP' : Stacks.SheafOfModules.IsQuasicoherentOnSite
      (φ'.toModulesHom.pullbackModules.obj
        ((SheafOfModules.pushforward (𝟙 (Stacks.SheafOfModules.reindexRing J' e
          (Stacks.SheafOfModules.Tensor.ringSheaf Yring.O)))).obj
          ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
              (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
              (Stacks.AlgebraicGeometry.schemeSpace
                (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M))) :=
    φ'.isQuasicoherentOnSite_pullbackModules _ hL'
  have iso1 : ψ.toModulesHom.pullbackModules.obj
        ((SheafOfModules.pushforward (𝟙 (Stacks.SheafOfModules.reindexRing J' e
          (Stacks.SheafOfModules.Tensor.ringSheaf Yring.O)))).obj
          ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
              (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
              (Stacks.AlgebraicGeometry.schemeSpace
                (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M)) ≅
      ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M) := by
    have hθ : θ.toModulesHom.pullbackModules ≅
        (Stacks.SheafOfModules.reindexEquivalence e
          (Stacks.SheafOfModules.Tensor.ringSheaf Yring.O)).functor :=
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_toRingedToposModulesHom θ) ▸
        Stacks.SheafOfModules.pullbackModulesReindexIsoAnyUniverse J' e Yring.O
    exact (ψ.toModulesHom.pullbackModules.mapIso (hθ.app _).symm) ≪≫
      θ.pullbackModulesInverseObjIso _
  have iso2 : φ''.toModulesHom.pullbackModules.obj
        ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
            (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M) ≅
      (schemeSiteExtensionFunctor t B hV hW).obj
        ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
            (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M) := by
    haveI : φ''.toToposHom.pushforward.IsEquivalence :=
      (spaceEtaleToStackFunctor_isContinuous_and_equiv t B hV hW).2
    haveI : Xring.J.HasSheafCompose (forget RingCat.{u + 1}) :=
      Stacks.AlgebraicGeometry.hasSheafCompose_forget_ringCat Xring.J
    haveI : Yring.J.HasSheafCompose (forget RingCat.{u + 1}) :=
      Stacks.AlgebraicGeometry.hasSheafCompose_forget_ringCat Yring.J
    haveI : Xring.J.HasSheafCompose (forget CommRingCat.{u + 1}) :=
      Stacks.AlgebraicGeometry.hasSheafCompose_forget_commRingCat Xring.J
    haveI : Yring.J.HasSheafCompose (forget CommRingCat.{u + 1}) :=
      Stacks.AlgebraicGeometry.hasSheafCompose_forget_commRingCat Yring.J
    haveI : IsIso φ''.fSharp :=
      inferInstanceAs (IsIso (spaceEtaleStructureSheafIso t B hV hW).hom)
    have hcommEq : φ''.fSharpInverseImage = (spaceEtale_eTgt t B hV hW).hom := by
      have hhom : (Stacks.Sheaves.ToposPushforward.commRingImageAdjunction
          φ''.toToposHom).homEquiv Yring.O Xring.O φ''.fSharpInverseImage = φ''.fSharp :=
        Stacks.AlgebraicGeometry.RingedToposHom.homEquiv_fSharpInverseImage φ''
      apply Equiv.injective ((Stacks.Sheaves.ToposPushforward.commRingImageAdjunction
        φ''.toToposHom).homEquiv _ _)
      rw [hhom]
      symm
      apply (sheafCompose Yring.J (forget CommRingCat.{u + 1})).map_injective
      change (sheafCompose Yring.J (forget CommRingCat.{u + 1})).map
        (φ''.toToposHom.ringAdjunction.homEquiv _ _ (spaceEtale_eTgt t B hV hW).hom) = _
      rw [Stacks.MorphismOfTopoi.ringAdjunction_homEquiv_forget]
      obtain ⟨-, -, heTgt⟩ := spaceEtale_ringSquare_eTgt t t (𝟙 V) (Category.comp_id t) B hV hW hV
      rw [heTgt]
      exact Equiv.apply_symm_apply _ _
    haveI : IsIso φ''.fSharpInverseImage :=
      hcommEq ▸ inferInstanceAs (IsIso (spaceEtale_eTgt t B hV hW).hom)
    have hfsi : φ''.toModulesHom.fSharpInverseImage =
        Stacks.CategoryTheory.Sheaf.squareTargetRing.{u + 1, u + 1, u + 1}
          (etaleTopology (schemeStack W).toSchPseudofunctor) (spaceEtale_eTgt t B hV hW).hom := by
      have h1 := Stacks.AlgebraicGeometry.RingedToposHom.forgetCommRingSheaf_map_fSharpInverseImage φ''
      rw [hcommEq] at h1
      exact h1.symm
    haveI : IsIso φ''.toModulesHom.fSharpInverseImage :=
      hfsi ▸ inferInstanceAs (IsIso (Stacks.CategoryTheory.Sheaf.squareTargetRing.{u + 1, u + 1, u + 1}
        (etaleTopology (schemeStack W).toSchPseudofunctor) (spaceEtale_eTgt t B hV hW).hom))
    have hfun : (Stacks.Sheaves.RingedToposModules.inverseImageModules φtt
          (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B V hV
              (Stacks.AlgebraicGeometry.schemeSpace
                (Stacks.AlgebraicGeometry.siteObject B V hV hW t)))) ⋙
          SheafOfModules.restrictScalars (asIso φ''.toModulesHom.fSharpInverseImage).inv) =
        (Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u + 1, u + 1, u + 1, u + 1, u, u}
            (etaleTopology (schemeStack W).toSchPseudofunctor)
            (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV
              (Stacks.AlgebraicGeometry.schemeSpace
                (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj)
            (spaceEtaleToStackToposHom t B hV hW)
            (B := Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B V hV
              (Stacks.AlgebraicGeometry.schemeSpace
                (Stacks.AlgebraicGeometry.siteObject B V hV hW t))) ⋙
          Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1}
            (etaleTopology (schemeStack W).toSchPseudofunctor)
            (CategoryTheory.inv (spaceEtale_eTgt t B hV hW).hom)) := by
      congr 1
      simp only [hfsi]
      simp only [Stacks.CategoryTheory.Sheaf.squareRestrict, Stacks.CategoryTheory.Sheaf.squareTargetRing,
        CategoryTheory.Functor.map_inv, CategoryTheory.asIso_inv]
    rw [schemeSiteExtensionFunctor_eq t B hV hW]
    exact (Functor.isoWhiskerLeft _
        (Stacks.Sheaves.RingedToposModules.RingedToposHom.extendScalarsFSharpIsoRestrictScalarsOfIsIso
          φ''.toModulesHom)).app _ ≪≫
      eqToIso (congrFun (congrArg Functor.obj hfun) _)
  have hiso' : φ'.toModulesHom.pullbackModules.obj
        ((SheafOfModules.pushforward (𝟙 (Stacks.SheafOfModules.reindexRing J' e
          (Stacks.SheafOfModules.Tensor.ringSheaf Yring.O)))).obj
          ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
              (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
              (Stacks.AlgebraicGeometry.schemeSpace
                (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M)) ≅
      (schemeSiteExtensionFunctor t B hV hW).obj
        ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
            (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M) :=
    (Stacks.SheafOfModules.pullbackModulesCompAdjIso φ'' ψ).app _ ≪≫
      (φ''.toModulesHom.pullbackModules.mapIso iso1) ≪≫ iso2
  have hExt : Stacks.SheafOfModules.IsQuasicoherentOnSite
      ((schemeSiteExtensionFunctor t B hV hW).obj
        ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
            (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M)) :=
    Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso hiso' hP'
  exact (Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite
    (M := (schemeSiteExtensionFunctor t B hV hW).obj
      ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property)).obj M))).mpr hExt

end HodgeAtoms.Stack
