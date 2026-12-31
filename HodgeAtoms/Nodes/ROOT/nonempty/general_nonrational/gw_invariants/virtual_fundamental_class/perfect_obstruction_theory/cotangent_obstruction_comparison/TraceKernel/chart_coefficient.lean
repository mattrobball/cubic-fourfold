module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.coefficient_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.ideal_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.squarezero_mate
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits

set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [local irreducible] inducedEtaleRingedToposMorphism SchemeEtaleZariski.etaleZariskiRingedToposMorphism
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

/-- A conormal model arises from a chart comparison of the ambient ideal and its pullback. -/
def traceKernel_chart_conormal_model {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))] :
    let hPdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hUdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hPdm hUdm
    let Q := cotangentKernelInQuotientRing.{u + 1} gi.structureMap
    (uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U Q) → Prop := fun model =>
    let hPdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hUdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hPdm hUdm
    let Q := cotangentKernelInQuotientRing.{u + 1} gi.structureMap
    let A := (Sheaf.ringedInverseImage gi.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨gi.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    let G := Sheaf.modulePullback.{u+1} _ _ gi
    let IE := (normalChartEtaleModule P).obj i.ker.sheaf
    ∃ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
            schemeEtaleZariskiModulePresheaf P IE)
          (k : F.obj IE ≅ cotangentKernelInSourceRing.{u+1} gi.structureMap) (m : G.obj IE ⟶ Q),
        isChartEtaleModuleComparison P i.ker.sheaf IE rP (𝟙 _) ∧
        isChartCotangentKernelComparison i k ∧ isChartConormalModuleMap i k m ∧
        isChartModulePullbackMap i i.ker.sheaf IE Q rP model m

attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
/-- For a commuting square the square-zero coefficient map sends
each pulled generator to the image under the conormal map. -/
theorem traceKernel_chart_mate_formula
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] (w : i' ≫ r = h ≫ i)
    (hi : IsSquareZeroThickening i) (hi' : IsSquareZeroThickening i')
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U')))] :
    let hPdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hUdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hPdm hUdm
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i') hP'dm hU'dm
    let _gr := inducedEtaleRingedToposMorphism (schemeStackMap r) hPdm hP'dm
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hUdm hU'dm
    let Q := cotangentKernelInQuotientRing.{u + 1} gi.structureMap
    let Q' := cotangentKernelInQuotientRing.{u + 1} gi'.structureMap
    ∀ (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U Q)
    (model' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' Q'),
    traceKernel_chart_conormal_model i model →
    traceKernel_chart_conormal_model i' model' →
    let d := squareZeroEtaleCoefficientMap hi hi' w.symm
    let f := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalSquareMap w ≫ i'.conormalObjIsoPullbackKer.hom
    ∀ (W : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, W)),
      model'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (f.app _ (h.pullbackSections _ W x))) =
        chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _ gh).homEquiv Q Q' d)
          W (model.hom.app (op W) (ULift.up x)) := by
  refine fun model model' h₁ h₂ => ?_
  obtain ⟨rP,k,m,hE,hk,hm,hp⟩ := h₁
  obtain ⟨rP',k',m',hE',hk',hm',hp'⟩ := h₂
  with_reducible_and_instances
    exact chartConormalMate_squareZero w hi hi' model model'
      rP k m hE hk hm hp rP' k' m' hE' hk' hm' hp'

end HodgeAtoms.Stack
