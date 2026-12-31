module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.moduleDirectImage_square_mate_app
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
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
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

-- Recovered from the pullback section calculation in e2a1e7c6d938.
theorem chartModulePullback_eq_of_heq {U P : Scheme.{u}} (i : U ⟶ P)
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (W : P.Opens)
    (a : (schemeEtaleZariskiModulePresheaf U B).obj
      (op ((TopologicalSpace.Opens.map i.base).obj W)))
    (b : ((zariskiLiftedRingedToposMorphism.{u, u + 1} i).geometric.R.obj
      ((SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} U).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).obj B))).obj.obj
      (op (AsSmall.equiv.functor.obj W)))
    (hab : HEq a b) :
    set_option backward.isDefEq.respectTransparency false in
    a = b := by
  set_option backward.isDefEq.respectTransparency false in
  exact eq_of_heq hab

theorem chartDirectImage_square_mate_app {U P : Scheme.{u}} (i : U ⟶ P)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (m : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj A ⟶ B)
    (W : P.Opens)
    (x : ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj A).val.obj
      (op (AsSmall.equiv.functor.obj W))) :
    type_of% (moduleDirectImage_square_mate_app
    (zariskiLiftedRingedToposMorphism.{u,u+1} i) (etaleZariskiRingedToposMorphism U)
    (etaleZariskiRingedToposMorphism P)
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))
    (schemeEtaleZariskiRingedSquare i).choose (A := A) (N := B)
    ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).homEquiv A B m)
    (op (AsSmall.equiv.functor.obj W)) x) :=
  moduleDirectImage_square_mate_app
    (zariskiLiftedRingedToposMorphism.{u,u+1} i) (etaleZariskiRingedToposMorphism U)
    (etaleZariskiRingedToposMorphism P)
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))
    (schemeEtaleZariskiRingedSquare i).choose (A := A) (N := B)
    ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).homEquiv A B m)
    (op (AsSmall.equiv.functor.obj W)) x

end HodgeAtoms.Stack
