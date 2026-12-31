module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.evaluation_sections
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


/-- On the dense chart site the stack evaluation of a pure tensor gives
the value of the associated internal Hom section. -/
theorem dmTensorCoefficientEvaluation_sections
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
    (e : ΩX ⟶ M) (c : LX ⟶ (ihom M).obj N) (j : JX ⟶ N),
    (e ⊗ₘ c) ≫ (ihom.ev M).app N = dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J ≫ j →
    ∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
      (x : (dmModulePullbackObj hP hX r fΩ).val.obj (op U.object))
      (z : (dmModulePullbackObj hP hX r (fTY ⊗ πJ)).val.obj (op U.object)),
      (M.ihomObjEquiv N U (c.val.app (op U) z)).val.app (op (Over.mk (𝟙 U)))
        (e.val.app (op U) x) =
      j.val.app (op U) (evX.val.app (op U.object)
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf RX))
          (dmModulePullbackObj hP hX r fΩ) (dmModulePullbackObj hP hX r (fTY ⊗ πJ))).app
          (op U.object) (x ⊗ₜ[RX.obj.obj (op U.object)] z))) := by
  dsimp only
  intro M N e c j h U x z
  unfold dmTensorCoefficientEvaluation at h
  dsimp only at h
  let := schemeChartsDense X
  apply chartEvaluation_pushforward (F := inducedFunctor
    (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
    (R := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor) _ _ e c j _ U x z
  exact h

set_option cleanup.letToHave false in
/-- An evaluation coefficient isomorphism consists of compatible differential and ideal models with the indicated evaluation square. -/
theorem isEvaluationCoefficientIso_iff
    {S Y T T' : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    (i : T ⟶ T') (b' : T' ⟶ S)
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let Ω_et := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let TY := (ihom Ω_et).obj (𝟙_ (Modules (schemeStack Y)))
    let J := comparisonIdeal i
    let FModule := fixedSourceChartCoefficientModule i b' y X π f hf
    ∀ (coeffModule : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY J ≅ FModule),
    isEvaluationCoefficientIso y i b' hP fP πP X π f hf r ef eπ coeffModule ↔

  let hX := algebraicSpace_isDeligneMumford X
  let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let Ω_sch := (HodgeAtoms.schemeDifferentialPair y).1
  let hΩ_sch := HodgeAtoms.schemeDifferentialPair_isQuasicoherent y
  let J_sch := (Scheme.Modules.pullback i).obj i.ker.sheaf
  let hJ_sch := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
  let Ω_fixed : SheafOfModules.{u + 1} (ringCatSheaf RC) := quasiCoherentPullback X Y f Ω_sch hΩ_sch
  let J_fixed : SheafOfModules.{u + 1} (ringCatSheaf RC) := quasiCoherentPullback X T π J_sch hJ_sch
  let Ω_X_et : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
    (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Y) hP fP Ω_et))
  let J_X_et : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
    (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J))
  let coeff' : (dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY J :
      SheafOfModules.{u + 1} (ringCatSheaf RC)) ≅ (ihom Ω_fixed).obj J_fixed := coeffModule
  let εY := SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y
  let ringMapY :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction εY.geometric).homEquiv
      _ _ εY.structureMap
  let opensY : Y.Opens ≌ AsSmall.{u + 1} Y.Opens := AsSmall.equiv
  let gI := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
  let A_i := (Sheaf.ringedInverseImage gI.geometric).obj
    (structureSheafCommRing (schemeStack T').toSchPseudofunctor)
  let invImg : Sheaf.RingedToposMorphism
      (structureSheafCommRing (schemeStack T').toSchPseudofunctor) A_i :=
    ⟨gI.geometric, 𝟙 A_i⟩
  let F_i := Sheaf.modulePullback.{u + 1} _ _ invImg
  let G_i := Sheaf.modulePullback.{u + 1} _ _ gI
  let IE := (normalChartEtaleModule T').obj i.ker.sheaf
  ∃ (eΩ : Ω_X_et ≅ Ω_fixed) (eJ : J_X_et ≅ J_fixed),
    (eΩ.hom ⊗ₘ coeff'.hom) ≫ (ihom.ev Ω_fixed).app J_fixed =
      dmTensorCoefficientEvaluation (SDM Y) (SDM T) hP fP πP X r Ω_et J ≫ eJ.hom ∧
    (∃ modelΩ : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj Ω_sch.val ≅
        schemeEtaleZariskiModulePresheaf Y Ω_et,
      (∀ (W : Y.Opens) (x : Y.ringCatSheaf.obj.obj (op W)),
        modelΩ.hom.app (op W) (ULift.up ((HodgeAtoms.schemeDifferentialPair y).2.d x)) =
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
            (SDM S) (SDM Y)).structureMap).2.d
            (ringMapY.hom.app (op (opensY.functor.obj W)) (ULift.up x))) ∧
      isChartPullbackRealizationIso hP fP X r f ef Ω_sch hΩ_sch Ω_et modelΩ eΩ) ∧
    (∃ (modelJ : uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj J_sch.val ≅
          schemeEtaleZariskiModulePresheaf T J)
        (rT' : uliftModulePresheaf.{u + 1} T'.ringCatSheaf.obj i.ker.sheaf.val ≅
          schemeEtaleZariskiModulePresheaf T' IE)
        (k : F_i.obj IE ≅ cotangentKernelInSourceRing.{u + 1} gI.structureMap)
        (m : G_i.obj IE ⟶ J),
      isChartEtaleModuleComparison T' i.ker.sheaf IE rT' (𝟙 _) ∧
      isChartCotangentKernelComparison i k ∧
      isChartConormalModuleMap i k m ∧
      isChartModulePullbackMap i i.ker.sheaf IE J rT' modelJ m ∧
      isChartPullbackRealizationIso hP πP X r π eπ J_sch hJ_sch J modelJ eJ) := by
  refine fun _ => ?_
  unfold isEvaluationCoefficientIso
  dsimp only
  with_reducible_and_instances exact Iff.rfl

end HodgeAtoms.Stack
