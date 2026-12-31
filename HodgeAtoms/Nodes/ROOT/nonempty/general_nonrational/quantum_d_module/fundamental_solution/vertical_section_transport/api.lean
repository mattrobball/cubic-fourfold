module
public import StacksCore.CategoryTheory.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_realized_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartPullback_mate
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_evaluation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_evaluation
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.differentials.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "ModE[" T "]" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
local notation "E[" U "]" => etaleZariskiRingedToposMorphism U
local notation "L[" U "]" => nativeZariskiModuleLift U
set_option quotPrecheck false in
local notation "η[" T ", " M ", " W ", " s "]" =>
  ((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
    ((nativeZariskiPresheafLift T).obj M)).app (op (AsSmall.equiv.functor.obj W)) (ULift.up s)

set_option quotPrecheck false in
local notation "Z[" T "]" => SheafOfModules.{1} (ringCatSheaf
  (zariskiLiftedCommRingSheaf.{0,1} T).1)
set_option quotPrecheck false in
local notation "G[" g ", " U ", " V "]" =>
  inducedEtaleRingedToposMorphism (schemeStackMap g)
    (schemeStack_isDeligneMumford U)
    (schemeStack_isDeligneMumford V)

open scoped Bicategory Pseudofunctor.StrongTrans
local notation "D[" A "]" => schemeStack_isDeligneMumford A
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism
-- Match the finite-limit instance on additive groups in the two direct image formulas.
attribute [local instance 2000] CategoryTheory.Regular.toHasFiniteLimits
attribute [local irreducible] Sheaf.moduleDirectImage structureSheafCommRing in
set_option cleanup.letToHave false in
/-- The mate identity for arbitrary witnesses of the Deligne–Mumford property. -/
theorem schemeOpenMateMap_eq {U P : Scheme.{0}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (hP : IsDeligneMumford (schemeStack P)) (hU : IsDeligneMumford (schemeStack U))
    (θ : (normalChartEtaleModule P).obj N ≅ A)
    (m : (Sheaf.modulePullback.{1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU)).obj A ⟶ B) :
    let z := zariskiLiftedRingedToposMorphism.{0,1} i
    let eU := etaleZariskiRingedToposMorphism U
    let b := (normalChartEtaleModulePullbackComparison i).hom.app N ≫
        (Sheaf.modulePullback.{1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU)).map θ.hom ≫ m
    let α := (Sheaf.modulePullbackDirectImageAdjunction _ _ eU).homEquiv
      ((nativeZariskiModuleLift U).obj ((Scheme.Modules.pullback i).obj N)) B b
    let lhs := (Sheaf.modulePullbackDirectImageAdjunction _ _ z).homEquiv
      ((nativeZariskiModuleLift P).obj N) ((Sheaf.moduleDirectImage eU).obj B)
      ((nativeZariskiLift_pullback i).app N ≫ α)
    let eP := etaleZariskiRingedToposMorphism P
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let β := (Sheaf.modulePullbackDirectImageAdjunction _ _ eP).homEquiv
      ((nativeZariskiModuleLift P).obj N) A θ.hom
    let mate := (Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A B m
    let k := (Sheaf.moduleDirectImage eP).map mate ≫
      ((Sheaf.moduleDirectImageCompIso eP g) ≪≫
        Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare i).choose ≪≫
        (Sheaf.moduleDirectImageCompIso z eU).symm).hom.app B
    lhs = β ≫ k := by
  have eP : hP = algebraicSpace_isDeligneMumford
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj P) := Subsingleton.elim _ _
  have eU : hU = algebraicSpace_isDeligneMumford
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U) := Subsingleton.elim _ _
  subst hP hU
  exact chartPullback_mate i N A B θ m

unseal dmModulePullback in
set_option cleanup.letToHave false in
/-- Evaluation on an open is evaluation of the adjoint at the inverse image point. -/
theorem schemeOpenEvaluation_eq {U P : Scheme.{0}} (i : U ⟶ P)
    {A : ModE[P]} {B : ModE[U]}
    (m : (dmModulePullback (schemeStackMap i) (D[P]) (D[U])).obj A ⟶ B)
    (W : P.Opens) (y : A.val.obj (op ((opensEtaleObjects P).obj W))) :
    let F := (SheafOfModules.toSheaf _ ⋙
      sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor)
        (forget AddCommGrpCat.{1})).obj B
    evaluateDirectImageSection (F := F) (G[i, P, U]).geometric (exists_chartPullbackPoint i W).choose
      (((dmModulePullbackAdj (schemeStackMap i) (D[P]) (D[U])).homEquiv A B m).val.app
        (op ((opensEtaleObjects P).obj W)) y) = schemeOpenEvaluation i m W y := by
  rfl

unseal dmModulePullback in
set_option cleanup.letToHave false in
/-- Evaluation of the composite direct image map is independent of the chosen presentation of the adjunction. -/
theorem schemeOpenMateMap_apply {U P : Scheme.{0}} (i : U ⟶ P)
    {A : ModE[P]} {B : ModE[U]}
    (m : (Sheaf.modulePullback.{1} _ _ (G[i, P, U])).obj A ⟶ B)
    (a : Sheaf.modulePullback.{1} _ _ (G[i, P, U]) ⊣ Sheaf.moduleDirectImage (G[i, P, U]))
    (ha : a = dmModulePullbackAdj (schemeStackMap i) (D[P]) (D[U]))
    (W : P.Opens) (y : A.val.obj (op ((opensEtaleObjects P).obj W))) :
    let z := zariskiLiftedRingedToposMorphism.{0,1} i
    let eU := E[U]
    let eP := E[P]
    let g := G[i, P, U]
    let t := a.homEquiv A B m
    let k := (Sheaf.moduleDirectImage eP).map t ≫
      ((Sheaf.moduleDirectImageCompIso eP g) ≪≫
        Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare i).choose ≪≫
        (Sheaf.moduleDirectImageCompIso z eU).symm).hom.app B
    k.val.app (op (AsSmall.equiv.functor.obj W)) y = schemeOpenEvaluation i m W y := by
  subst a
  exact (schemeOpenDirectImage_eval i W A B
    ((dmModulePullbackAdj (schemeStackMap i) (D[P]) (D[U])).homEquiv A B m) y).trans
      (schemeOpenEvaluation_eq i m W y)

end HodgeAtoms.Stack
