module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.coefficient_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.eval_rep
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
/-- Obtain the two realizations and their evaluation law directly on
sections of an abelian representative of the fixed source coefficient. -/
theorem isEvaluationCoefficientIso_sections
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
    let TY := (ihom Ω_et).obj (𝟙_ (Modules (ofAlgSpace (AlgSpace.ofScheme.obj Y))))
    let J := comparisonIdeal i
    let FModule := fixedSourceChartCoefficientModule i b' y X π f hf
    ∀ (coeffModule : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY J ≅ FModule),
    isEvaluationCoefficientIso y i b' hP fP πP X π f hf r ef eπ
      (eqToIso (congrArg (fun M => dmTensorCoefficientOnSchemeCharts
        (SDM Y) (SDM T) hP fP πP X r M J) (Eq.refl TY)) ≪≫ coeffModule) →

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
  let RY := structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj Y)).toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let φf := inducedEtaleRingedToposMorphism (X := ofAlgSpace (AlgSpace.ofScheme.obj Y)) fP (SDM Y) hP
  let φr := inducedEtaleRingedToposMorphism r hP hX
  letI := Sheaf.modulePullbackMonoidal RY RP φf
  letI := Sheaf.modulePullbackMonoidal RP RX φr
  let fΩ := dmModulePullbackObj (SDM Y) hP fP Ω_et
  let fTY := dmModulePullbackObj (SDM Y) hP fP TY
  let πJ := dmModulePullbackObj (SDM T) hP πP J
  let evY : Ω_et ⊗ TY ⟶ 𝟙_ (DifferentialStackModules (ofAlgSpace (AlgSpace.ofScheme.obj Y))) := (ihom.ev Ω_et).app (𝟙_ _)
  let evP : fΩ ⊗ (fTY ⊗ πJ) ⟶ πJ :=
    (α_ fΩ fTY πJ).inv ≫
      ((Functor.LaxMonoidal.μ (Sheaf.modulePullback RY RP φf) Ω_et TY ≫
          (Sheaf.modulePullback RY RP φf).map evY ≫
          Functor.OplaxMonoidal.η (Sheaf.modulePullback RY RP φf)) ▷ πJ) ≫
      (λ_ πJ).hom
  let evX : dmModulePullbackObj hP hX r fΩ ⊗
      dmModulePullbackObj hP hX r (fTY ⊗ πJ) ⟶
      dmModulePullbackObj hP hX r πJ :=
    Functor.LaxMonoidal.μ (Sheaf.modulePullback RP RX φr) fΩ (fTY ⊗ πJ) ≫
      (Sheaf.modulePullback RP RX φr).map evP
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
        (SheafOfModules.toSheaf (ringCatSheaf RC)).obj ((ihom Ω_fixed).obj J_fixed)),
    HEq a ((SheafOfModules.toSheaf (ringCatSheaf RC)).mapIso coeffModule).hom →
  ∃ (eΩ : Ω_X_et ≅ Ω_fixed) (eJ : J_X_et ≅ J_fixed),
    (∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
      (x : (dmModulePullbackObj hP hX r fΩ).val.obj (op U.object))
      (z : (dmModulePullbackObj hP hX r (fTY ⊗ πJ)).val.obj (op U.object)),
      (Ω_fixed.ihomObjEquiv J_fixed U (a.hom.app (op U) z)).val.app (op (Over.mk (𝟙 U)))
        (eΩ.hom.val.app (op U) x) =
      eJ.hom.val.app (op U) (evX.val.app (op U.object)
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf RX))
          (dmModulePullbackObj hP hX r fΩ) (dmModulePullbackObj hP hX r (fTY ⊗ πJ))).app
          (op U.object) (x ⊗ₜ[RX.obj.obj (op U.object)] z)))) ∧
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
  dsimp only
  intro coeffModule he
  erw [Iso.refl_trans] at he
  obtain ⟨eΩ, eJ, hEval, hΩ, hJ⟩ :=
    (isEvaluationCoefficientIso_iff y i b' hP fP πP X π f hf r ef eπ coeffModule).mp he
  intro a ha
  refine ⟨eΩ, eJ, ?_, hΩ, hJ⟩

  have hs := dmTensorCoefficient_eval_representative (SDM Y) (SDM T) hP fP πP X r (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1 (comparisonIdeal i)
    eΩ.hom coeffModule eJ.hom hEval
  dsimp only at hs
  have h := hs a ha
  intro U x z
  exact h U x z

end HodgeAtoms.Stack
