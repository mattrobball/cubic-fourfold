module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartSheafification_homEquiv_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.nativeMate_unit_apply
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
attribute [local irreducible] Sheaf.modulePullback Scheme.Modules.pullback
  CategoryTheory.Functor.leftAdjoint SheafOfModules.pullback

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

theorem zariskiLifted_moduleDirectImage_map_app {U P : Scheme.{u}} (i : U ⟶ P)
    {A B : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).1)}
    (α : A ⟶ B) (W : P.Opens)
    (t : A.val.obj (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W)))) :
    ((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} i)).map α).val.app
      (op (AsSmall.equiv.functor.obj W)) t =
    α.val.app (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W))) t := by
  rfl

theorem chartNativeMate_postcompose {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (F : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).1))
    (α : (nativeZariskiModuleLift U).obj ((Scheme.Modules.pullback i).obj N) ⟶ F)
 :
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ z
    let L := (Scheme.Modules.pullback i).obj N
    adj.homEquiv ((nativeZariskiModuleLift P).obj N) F ((nativeZariskiLift_pullback i).app N ≫ α) =
      adj.homEquiv ((nativeZariskiModuleLift P).obj N) ((nativeZariskiModuleLift U).obj L)
        ((nativeZariskiLift_pullback i).app N) ≫ (Sheaf.moduleDirectImage z).map α := by
  intro z adj L
  exact (
      adj.homEquiv_naturality_right (X := (nativeZariskiModuleLift P).obj N)
        (Y := (nativeZariskiModuleLift U).obj L)
        (Y' := F) ((nativeZariskiLift_pullback i).app N) α)

theorem chartDirectImage_comp_apply {U P : Scheme.{u}} (i : U ⟶ P)
    {A B : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).1)}
    {M : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1)}
    (α : A ⟶ B) (W : P.Opens)
    (m : M ⟶ (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} i)).obj A)
    (f : M ⟶ (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} i)).obj B)
    (s : M.val.obj (op (AsSmall.equiv.functor.obj W)))
    (t : A.val.obj (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W))))
    (he : f = m ≫ (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} i)).map α)
    (hm : m.val.app (op (AsSmall.equiv.functor.obj W)) s = t) :
    f.val.app (op (AsSmall.equiv.functor.obj W)) s =
    α.val.app (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W))) t := by
  subst f
  exact (congrArg (fun v => ((Sheaf.moduleDirectImage
    (zariskiLiftedRingedToposMorphism.{u,u+1} i)).map α).val.app
      (op (AsSmall.equiv.functor.obj W)) v) hm).trans
        (zariskiLifted_moduleDirectImage_map_app i α W t)

theorem chartNativeMate_comp_app {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (F : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).1))
    (α : (nativeZariskiModuleLift U).obj ((Scheme.Modules.pullback i).obj N) ⟶ F)
    (W : P.Opens) (s : N.val.obj (op W)) :
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let lhs := (Sheaf.modulePullbackDirectImageAdjunction _ _ z).homEquiv
      ((nativeZariskiModuleLift P).obj N) F ((nativeZariskiLift_pullback i).app N ≫ α)
    (((PresheafOfModules.sheafificationAdjunction.{u+1}
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
        ((nativeZariskiPresheafLift P).obj N) ((Sheaf.moduleDirectImage z).obj F)) lhs).app
          (op (AsSmall.equiv.functor.obj W)) (ULift.up s) =
    (((PresheafOfModules.sheafificationAdjunction.{u+1}
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} U).1).obj)).homEquiv
        ((nativeZariskiPresheafLift U).obj ((Scheme.Modules.pullback i).obj N)) F) α).app
          (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W)))
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
            (op W) s)) := by
  dsimp only
  have hm := nativeMate_unit_apply i N W s

  have eq := chartNativeMate_postcompose i N F α
  have h₁ := chartSheafification_homEquiv_app P N ((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} i)).obj F)
    ((Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} i)).homEquiv
      ((nativeZariskiModuleLift P).obj N) F
      ((nativeZariskiLift_pullback i).app N ≫ α))
    (op ((AsSmall.equiv : P.Opens ≌ AsSmall.{u+1} P.Opens).functor.obj W)) (ULift.up s)
  have h₂ := chartSheafification_homEquiv_app U ((Scheme.Modules.pullback i).obj N) F α
    (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W)))
        (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s))
  dsimp only at eq hm
  have h₅ := chartDirectImage_comp_apply i (M := (nativeZariskiModuleLift P).obj N) α W
    ((Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} i)).homEquiv
      ((nativeZariskiModuleLift P).obj N) ((nativeZariskiModuleLift U).obj ((Scheme.Modules.pullback i).obj N))
      ((nativeZariskiLift_pullback i).app N))
    ((Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} i)).homEquiv
      ((nativeZariskiModuleLift P).obj N) F
      ((nativeZariskiLift_pullback i).app N ≫ α))
    (((PresheafOfModules.sheafificationAdjunction.{u+1} (𝟙 _)).unit.app
      ((nativeZariskiPresheafLift P).obj N)).app
    (op ((AsSmall.equiv : P.Opens ≌ AsSmall.{u+1} P.Opens).functor.obj W)) (ULift.up s))
    (((PresheafOfModules.sheafificationAdjunction.{u+1} (𝟙 _)).unit.app
      ((nativeZariskiPresheafLift U).obj ((Scheme.Modules.pullback i).obj N))).app
        (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map i.base).obj W)))
        (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s))) eq hm
  have h₆ := h₅.trans h₂.symm
  have h₇ := h₁.trans h₆
  with_reducible_and_instances exact h₇

end HodgeAtoms.Stack
