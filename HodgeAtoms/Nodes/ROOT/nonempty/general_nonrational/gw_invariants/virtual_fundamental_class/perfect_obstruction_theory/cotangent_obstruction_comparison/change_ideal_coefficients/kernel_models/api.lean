module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_cohom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.evaluation_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.kernel_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realize_next.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.differential_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.section_models.api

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
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

universe u

open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

set_option backward.isDefEq.respectTransparency true in
/-- Compatible Zariski kernel models suffice even when the differential
realizations in the two evaluation equations were chosen independently. -/
theorem chartCoefficientSquare_of_kernel_models
    {S T Y V₂ V₁ : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    (i₂ : T ⟶ V₂) (i₁ : T ⟶ V₁) (b₂' : V₂ ⟶ S) (b₁' : V₁ ⟶ S)
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π))
    (α : comparisonIdeal i₂ ⟶ comparisonIdeal i₁) :
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
    (SDM S) (SDM Y)).structureMap).1
  let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  let h₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
  let h₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
  let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let B : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f (HodgeAtoms.schemeDifferentialPair y).1
    (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y)
  let K₂ : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J₂ h₂
  let K₁ : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J₁ h₁
  let Charts := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
  ∀ (hf₂' : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂'))
    (hf₁' : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁'))
    (w₂ : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₂) ≅
      fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂')
    (w₁ : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY (comparisonIdeal i₁) ≅
      fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁')
    (φ : (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂') ⟶
      (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁'))
    (v : J₂ ⟶ J₁),
    isEvaluationCoefficientIso y i₂ b₂' hP fP πP X π f hf₂' r ef eπ w₂ →
    isEvaluationCoefficientIso y i₁ b₁' hP fP πP X π f hf₁' r ef eπ w₁ →
    (let I₂ := (normalChartEtaleModule V₂).obj i₂.ker.sheaf
    let g₂ := inducedEtaleRingedToposMorphism (schemeStackMap i₂) (SDM V₂) (SDM T)
    let R₂ := (Sheaf.ringedInverseImage g₂.geometric).obj (EtaleRing V₂)
    let t₂ : Sheaf.RingedToposMorphism (EtaleRing V₂) R₂ := ⟨g₂.geometric, 𝟙 R₂⟩
    let M₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let I₁ := (normalChartEtaleModule V₁).obj i₁.ker.sheaf
    let g₁ := inducedEtaleRingedToposMorphism (schemeStackMap i₁) (SDM V₁) (SDM T)
    let R₁ := (Sheaf.ringedInverseImage g₁.geometric).obj (EtaleRing V₁)
    let t₁ : Sheaf.RingedToposMorphism (EtaleRing V₁) R₁ := ⟨g₁.geometric, 𝟙 R₁⟩
    let M₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    ∀ (l₂ : uliftModulePresheaf.{u+1} T.ringCatSheaf.obj M₂.val ≅
        schemeEtaleZariskiModulePresheaf T (comparisonIdeal i₂))
      (r₂ : uliftModulePresheaf.{u+1} V₂.ringCatSheaf.obj i₂.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf V₂ I₂)
      (e₂ : (Sheaf.modulePullback.{u+1} _ _ t₂).obj I₂ ≅ cotangentKernelInSourceRing.{u+1} g₂.structureMap)
      (m₂ : (Sheaf.modulePullback.{u+1} _ _ g₂).obj I₂ ⟶ comparisonIdeal i₂)
      (l₁ : uliftModulePresheaf.{u+1} T.ringCatSheaf.obj M₁.val ≅
        schemeEtaleZariskiModulePresheaf T (comparisonIdeal i₁))
      (r₁ : uliftModulePresheaf.{u+1} V₁.ringCatSheaf.obj i₁.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf V₁ I₁)
      (e₁ : (Sheaf.modulePullback.{u+1} _ _ t₁).obj I₁ ≅ cotangentKernelInSourceRing.{u+1} g₁.structureMap)
      (m₁ : (Sheaf.modulePullback.{u+1} _ _ g₁).obj I₁ ⟶ comparisonIdeal i₁),
      isChartEtaleModuleComparison V₂ i₂.ker.sheaf I₂ r₂ (𝟙 _) →
      isChartCotangentKernelComparison i₂ e₂ →
      isChartConormalModuleMap i₂ e₂ m₂ →
      isChartModulePullbackMap i₂ i₂.ker.sheaf I₂ (comparisonIdeal i₂) r₂ l₂ m₂ →
      isChartEtaleModuleComparison V₁ i₁.ker.sheaf I₁ r₁ (𝟙 _) →
      isChartCotangentKernelComparison i₁ e₁ →
      isChartConormalModuleMap i₁ e₁ m₁ →
      isChartModulePullbackMap i₁ i₁.ker.sheaf I₁ (comparisonIdeal i₁) r₁ l₁ m₁ →
      ∀ (V : T.Opens) (x : Γ(M₂, V)),
        ((Zar T).map α).val.app (small V)
          (l₂.hom.app (op V) (ULift.up x)) =
            l₁.hom.app (op V) (ULift.up (v.app V x))) →
    (∀ (U : Charts) (t : ((SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂')).obj.obj (op U)) (x : B.val.obj (op U)),
      let ev := (SheafOfModules.ihomObjEquiv (R := RC) B K₂ U t).val.app (op (Over.mk (𝟙 U)))
      let ev' := (SheafOfModules.ihomObjEquiv (R := RC) B K₁ U
        (φ.hom.app (op U) t)).val.app (op (Over.mk (𝟙 U)))
      ev' x = ULift.up (((Scheme.Modules.pullback
        (schemeChartToBase U (algebraicSpaceStackMap π))).map v).app ⊤ (ev x).down)) →
    dmChartCoefficientSquare (SDM Y) (SDM T) hP fP πP X r TY α
      ((SheafOfModules.toSheaf (O X)).mapIso w₂) ((SheafOfModules.toSheaf (O X)).mapIso w₁) φ := by
  refine fun hf₂' hf₁' w₂ w₁ φ v htst₂ htst₁ hmodels hval => ?_
  refine Exists.elim htst₂ fun d₂ H => Exists.elim H fun j₂ h₂ => ?_
  refine Exists.elim htst₁ fun d₁ H => Exists.elim H fun j₁ h₁ => ?_
  refine h₂.2.1.elim fun lΩ₂ H => ?_
  have hd₂ := H.1
  have hr₂ := H.2
  refine h₁.2.1.elim fun lΩ₁ H => ?_
  have hd₁ := H.1
  have hr₁ := H.2
  have hΩ : lΩ₂ = lΩ₁ := chartDifferentialIso_ext y lΩ₂ lΩ₁
    (fun W x => (hd₂ W x).trans (hd₁ W x).symm)
  rw [← hΩ] at hr₁
  have hd := chartPullbackRealizationIso_unique hP fP X r f ef
    _ (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y) _ lΩ₂ d₂ d₁ hr₂ hr₁
  refine h₂.2.2.elim fun l₂ H => H.elim fun r₂ H =>
    H.elim fun c₂ H => H.elim fun m₂ H₂ => ?_
  refine h₁.2.2.elim fun l₁ H => H.elim fun r₁ H =>
    H.elim fun c₁ H => H.elim fun m₁ H₁ => ?_
  have hv : ∀ (V : T.Opens) (x : Γ((Scheme.Modules.pullback i₂).obj i₂.ker.sheaf, V)),
      ((Zar T).map α).val.app (small V) (l₂.hom.app (op V) (ULift.up x)) =
        l₁.hom.app (op V) (ULift.up (v.app V x)) := by
    as_aux_lemma =>
      exact hmodels l₂ r₂ c₂ m₂ l₁ r₁ c₁ m₁ H₂.1 H₂.2.1 H₂.2.2.1 H₂.2.2.2.1
        H₁.1 H₁.2.1 H₁.2.2.1 H₁.2.2.2.1
  have he₂ := h₂.1
  have he₁ := h₁.1
  rw [← hd] at he₁
  have hj₂ := H₂.2.2.2.2
  have hj₁ := H₁.2.2.2.2
  as_aux_lemma =>
    refine chartCoefficientSquare_of_section_models y i₂ i₁ b₂' b₁' hP fP πP X π f r eπ α
      hf₂' hf₁' w₂ w₁ φ v d₂ j₂ j₁ l₂ l₁ hj₂ hj₁ hv ?_ ?_ hval
    · as_aux_lemma =>
        dsimp only
        with_reducible exact he₂
    · as_aux_lemma =>
        dsimp only
        with_reducible exact he₁

end HodgeAtoms.Stack
