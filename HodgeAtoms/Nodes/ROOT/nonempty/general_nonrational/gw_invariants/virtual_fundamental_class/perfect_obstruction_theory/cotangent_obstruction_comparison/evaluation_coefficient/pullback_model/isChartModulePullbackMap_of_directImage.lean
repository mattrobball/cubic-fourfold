module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.moduleDirectImage_square_mate_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.direct_image_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chart_section_spec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chart_pullback_transport.api
/-!
# Zariski models of étale pullbacks
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local irreducible]
  HodgeAtoms.Stack.inducedEtaleRingedToposMorphism
  HodgeAtoms.Stack.inducedEtaleGeometricMorphism
  HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism
  CategoryTheory.Sheaf.moduleDirectImage
  CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction

theorem chartModulePullbackMap_spec_intro {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (m : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj A ⟶ B)
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    : type_of% (isChartModulePullbackMap_of_spec i N A B rP rU (SDM P) (SDM U)
    inferInstance inferInstance inferInstance inferInstance
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))) rfl HEq.rfl
    (moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))
    (moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    (moduleDirectImage_comp_underlying
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)))
    (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta HEq.rfl m m HEq.rfl) :=
  isChartModulePullbackMap_of_spec i N A B rP rU (SDM P) (SDM U)
    inferInstance inferInstance inferInstance inferInstance
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))) rfl HEq.rfl
    (moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))
    (moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    (moduleDirectImage_comp_underlying
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)))
    (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta HEq.rfl m m HEq.rfl

theorem chartDirectImage_section_realized {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (m : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj A ⟶ B)
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (h : ∀ (W : P.Opens) (s : N.val.obj (op W)),
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let eU := etaleZariskiRingedToposMorphism U
    let eP := etaleZariskiRingedToposMorphism P
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let mate := (Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A B m
    let k := (Sheaf.moduleDirectImage eP).map mate ≫
      ((Sheaf.moduleDirectImageCompIso eP g) ≪≫
        Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare i).choose ≪≫
        (Sheaf.moduleDirectImageCompIso z eU).symm).hom.app B
    HEq (rU.hom.app (op ((TopologicalSpace.Opens.map i.base).obj W))
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
            (op W) s)))
        (k.val.app (op (AsSmall.equiv.functor.obj W)) (rP.hom.app (op W) (ULift.up s))))     (W : P.Opens) (s : N.val.obj (op W)) :
    type_of% (chartDirectImage_section_eq i A B m W
    (rP.hom.app (op W) (ULift.up s))
    (rU.hom.app (op ((TopologicalSpace.Opens.map i.base).obj W))
      (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
        (op W) s))) (h W s)) :=
  chartDirectImage_section_eq i A B m W
    (rP.hom.app (op W) (ULift.up s))
    (rU.hom.app (op ((TopologicalSpace.Opens.map i.base).obj W))
      (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
        (op W) s))) (h W s)

end HodgeAtoms.Stack
