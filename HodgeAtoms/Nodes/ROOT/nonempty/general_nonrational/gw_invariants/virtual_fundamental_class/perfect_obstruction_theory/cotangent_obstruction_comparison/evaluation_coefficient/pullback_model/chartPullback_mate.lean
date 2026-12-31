module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.square_mate.api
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
attribute [local irreducible] modulePullback moduleDirectImage inducedEtaleRingedToposMorphism structureSheafCommRing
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

set_option cleanup.letToHave false in
theorem chartPullback_mate {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (θ : (normalChartEtaleModule P).obj N ≅ A)
    (m : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj A ⟶ B) :
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let eU := etaleZariskiRingedToposMorphism U
    let b := (normalChartEtaleModulePullbackComparison i).hom.app N ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).map θ.hom ≫ m
    let α := (Sheaf.modulePullbackDirectImageAdjunction _ _ eU).homEquiv
      ((nativeZariskiModuleLift U).obj ((Scheme.Modules.pullback i).obj N)) B b
    let lhs := (Sheaf.modulePullbackDirectImageAdjunction _ _ z).homEquiv
      ((nativeZariskiModuleLift P).obj N) ((Sheaf.moduleDirectImage eU).obj B)
      ((nativeZariskiLift_pullback i).app N ≫ α)
    let eP := etaleZariskiRingedToposMorphism P
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let β := (Sheaf.modulePullbackDirectImageAdjunction _ _ eP).homEquiv
      ((nativeZariskiModuleLift P).obj N) A θ.hom
    let mate := (Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A B m
    let rhs := β ≫ (Sheaf.moduleDirectImage eP).map mate ≫
      ((Sheaf.moduleDirectImageCompIso eP g) ≪≫
        Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare i).choose ≪≫
        (Sheaf.moduleDirectImageCompIso z eU).symm).hom.app B
    lhs = rhs := by
  have ht := squareComparison_homEquiv
    (schemeEtaleZariskiRingedSquare i).choose
    ((nativeZariskiModuleLift P).obj N)
    ((nativeZariskiModuleLift U).obj ((Scheme.Modules.pullback i).obj N)) A B m
    ((nativeZariskiLift_pullback i).app N)
    ((asIso (nativeZariskiLift_pullback i)).inv.app N)
    ((asIso (nativeZariskiLift_pullback i)).hom_inv_id_app N)
    ((normalChartEtaleModulePullbackComparison i).hom.app N)
    (normalChartEtaleModulePullbackComparison_hom_app i N) θ.hom
  refine Eq.trans ?_ (Eq.trans ht ?_)
  · as_aux_lemma => rfl
  · refine congrArg₂ (@CategoryStruct.comp _ _ _ _ _) ?_ ?_
    · as_aux_lemma => rfl
    · refine congrArg₂ (@CategoryStruct.comp _ _ _ _ _) ?_ ?_
      · refine congrArg (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map ?_
        as_aux_lemma => rfl
      · rfl

end HodgeAtoms.Stack
