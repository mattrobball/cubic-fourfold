module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.curry_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.tensor_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.differential_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
/-!
# Existence of the evaluation coefficient isomorphism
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
set_option backward.isDefEq.respectTransparency false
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

/-- Realizations of the differentials and of the conormal module identify the tensor coefficient
with the fixed-source coefficient module, compatibly with evaluation. -/
theorem exists_coefficient_of_realizations
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford P) (fP : StackInGroupoids.Hom P Y) (πP : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Y) (J : DifferentialStackModules T)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (ringCatSheaf RC) := (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r (dmModulePullbackObj hY hP fP Ω))
    let JX : SheafOfModules.{u + 1} (ringCatSheaf RC) := (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r (dmModulePullbackObj hT hP πP J))
    let LX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r
        ((ihom Ω).obj (𝟙_ (DifferentialStackModules Y))) J
    ∀ {M N : SheafOfModules.{u + 1} (ringCatSheaf RC)} (eΩ : ΩX ≅ M) (eJ : JX ≅ N),
      ∃ c : LX ≅ (ihom M).obj N, (eΩ.hom ⊗ₘ c.hom) ≫ (ihom.ev M).app N =
        dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J ≫ eJ.hom := by
  intro RC ΩX JX LX M N eΩ eJ
  have := isIso_curry_dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J hΩ
  exact exists_iso_ihom_of_isIso_curry
    (dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J) eΩ eJ

/-- For a smooth scheme over an affine base and a square-zero thickening, the tensor coefficient on
scheme charts is identified with the fixed-source coefficient module by evaluation. -/
theorem exists_evaluationCoefficientIso
    {R : CommRingCat.{u}} {Y T T' : Scheme.{u}} (y : Y ⟶ Spec R) [Smooth y]
    (i : T ⟶ T') (hi : Thickening i) (b' : T' ⟶ Spec R)
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    ∃ coeff, isEvaluationCoefficientIso y i b' hP fP πP X π f hf r ef eπ coeff := by
  have hΩ := etaleNodalTargetDifferentials_isFiniteLocallyFree y (SDM Y) (SDM (Spec R))
  obtain ⟨eΩ, hD⟩ := exists_differentialRealization y hΩ hP fP X f r ef
  obtain ⟨eJ, hJ⟩ := exists_conormalRealization i hi hP πP X π r eπ
  obtain ⟨c, hc⟩ := exists_coefficient_of_realizations (SDM Y) (SDM T) hP fP πP X r _
    (comparisonIdeal i) hΩ eΩ eJ
  refine ⟨c, ?_⟩
  unfold isEvaluationCoefficientIso
  with_reducible exact ⟨eΩ, eJ, hc, hD, hJ⟩

end HodgeAtoms.Stack
