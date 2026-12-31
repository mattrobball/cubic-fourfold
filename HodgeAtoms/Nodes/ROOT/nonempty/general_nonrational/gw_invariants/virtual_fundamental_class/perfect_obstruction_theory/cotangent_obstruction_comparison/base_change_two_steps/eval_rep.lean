module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.coefficient_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.restricted_apply
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

universe u

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option cleanup.letToHave false
/-- Evaluation on a chart using the representative of the restricted
coefficient on abelian sheaves. -/
theorem dmTensorCoefficient_eval_representative
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Y) (πP : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Y) (J : DifferentialStackModules T) :
    let hX := algebraicSpace_isDeligneMumford X
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hY hP fP Ω))
    let LX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r TY J
    let JX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hT hP πP J))
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let φf := inducedEtaleRingedToposMorphism fP hY hP
  let φr := inducedEtaleRingedToposMorphism r hP hX
  letI := Sheaf.modulePullbackMonoidal RY RP φf
  letI := Sheaf.modulePullbackMonoidal RP RX φr
  let fΩ := dmModulePullbackObj hY hP fP Ω
  let fTY := dmModulePullbackObj hY hP fP TY
  let πJ := dmModulePullbackObj hT hP πP J
  let evY : Ω ⊗ TY ⟶ 𝟙_ (DifferentialStackModules Y) := (ihom.ev Ω).app (𝟙_ _)
  let evP : fΩ ⊗ (fTY ⊗ πJ) ⟶ πJ :=
    (α_ fΩ fTY πJ).inv ≫
      ((Functor.LaxMonoidal.μ (Sheaf.modulePullback RY RP φf) Ω TY ≫
          (Sheaf.modulePullback RY RP φf).map evY ≫
          Functor.OplaxMonoidal.η (Sheaf.modulePullback RY RP φf)) ▷ πJ) ≫
      (λ_ πJ).hom
  let evX : dmModulePullbackObj hP hX r fΩ ⊗
      dmModulePullbackObj hP hX r (fTY ⊗ πJ) ⟶
      dmModulePullbackObj hP hX r πJ :=
    Functor.LaxMonoidal.μ (Sheaf.modulePullback RP RX φr) fΩ (fTY ⊗ πJ) ≫
      (Sheaf.modulePullback RP RX φr).map evP
  ∀ {M N : SheafOfModules.{u+1} (ringCatSheaf RC)}
    (e : ΩX ⟶ M) (c : LX ≅ (ihom M).obj N) (j : JX ⟶ N),
    (e ⊗ₘ c.hom) ≫ (ihom.ev M).app N = dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J ≫ j →
    let V := SheafOfModules.toSheaf (ringCatSheaf RX)
    letI := schemeChartsDense X
    let R : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1} ⥤
        Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1} :=
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData
          (ofAlgSpace X).toSchPseudofunctor => Q.object)).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1}
        (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
    ∀ (a : R.obj (V.obj ((modulePullback RP RX φr).obj (fTY ⊗ πJ))) ⟶
        (SheafOfModules.toSheaf (ringCatSheaf RC)).obj ((ihom M).obj N)),
    HEq a ((SheafOfModules.toSheaf (ringCatSheaf RC)).mapIso c).hom →
    ∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
      (x : (dmModulePullbackObj hP hX r fΩ).val.obj (op U.object))
      (z : (dmModulePullbackObj hP hX r (fTY ⊗ πJ)).val.obj (op U.object)),
      (M.ihomObjEquiv N U (a.hom.app (op U) z)).val.app (op (Over.mk (𝟙 U)))
        (e.val.app (op U) x) =
      j.val.app (op U) (evX.val.app (op U.object)
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf RX))
          (dmModulePullbackObj hP hX r fΩ) (dmModulePullbackObj hP hX r (fTY ⊗ πJ))).app
          (op U.object) (x ⊗ₜ[RX.obj.obj (op U.object)] z))) := by
  dsimp only
  intro M N e c j h a ha U x z
  have hc := dmTensorCoefficient_restricted_apply hY hT hP fP πP X r
    ((ihom Ω).obj (𝟙_ (DifferentialStackModules Y))) J
    ((SheafOfModules.toSheaf _).mapIso c) a ha U z
  refine (congrArg (fun t => (M.ihomObjEquiv N U t).val.app
    (op (Over.mk (𝟙 U))) (e.val.app (op U) x)) hc).trans ?_
  exact dmTensorCoefficientEvaluation_sections hY hT hP fP πP X r Ω J e c.hom j h U x z

end HodgeAtoms.Stack
