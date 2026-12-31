module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_agreement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_models.api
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
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Nodes.«def».c.square_zero_thickening
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

/-- An ideal realization gives, on every chart, a compatible conormal model
together with section agreement and the canonical pullback map. -/
theorem traceKernel_chart_ideal_model {T T' : Scheme.{0}} (i : T ⟶ T') [IsClosedImmersion i]
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let J := comparisonIdeal i
    let N := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let hX := algebraicSpace_isDeligneMumford X
    let M := dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J)
    let hN := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
    ∀ (eJ : (restrictModuleToSchemeCharts X).obj M ≅ quasiCoherentPullback X T π N hN),
      isChartIdealRealization i hP πP X r π eπ eJ →
      ∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
          (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)),
        let gU := schemeChartToBase U (algebraicSpaceStackMap π)
        let MU := dmModulePullbackObj hX (SDM U.U) U.toX M
        ∃ (modelJ : uliftModulePresheaf.{1} T.ringCatSheaf.obj N.val ≅
            schemeEtaleZariskiModulePresheaf T J)
          (eComp : Cell(schemeStack U.U, schemeStack T;
            U.toX.vcomp (algebraicSpaceStackMap π), schemeStackMap gU))
          (rU : @Iso (PresheafOfModules.{1} U.U.ringCatSheaf.obj) _
            (uliftModulePresheaf.{1} U.U.ringCatSheaf.obj
              ((Scheme.Modules.pullback gU).obj N).val)
            (schemeEtaleZariskiModulePresheaf U.U MU)),
          traceKernel_chart_conormal_model i modelJ ∧
          isChartPullbackSectionAgreement X π N hN M eJ U rU ∧
          isChartModulePullbackMap gU N J MU modelJ rU
            (chartPullbackComparisonHom hP πP X r π eπ J U.toX gU eComp) := by
  intro J N hX M hN eJ hreal U gU MU
  obtain ⟨modelJ, rT', k, m, he, hk, hm, hpmap, hrealIso⟩ := hreal
  have hcone := traceKernel_chart_conormal_intro i modelJ rT' k m he hk hm hpmap
  obtain ⟨c, s, ha, mU, hmU, hpU, -⟩ :=
    traceKernel_chart_pullback_realization hP πP X r π eπ N hN J modelJ eJ hrealIso U
  have hmEq : mU = chartPullbackComparisonHom hP πP X r π eπ J U.toX gU c := eq_of_heq hmU
  subst hmEq
  exact ⟨modelJ, c, s, hcone, ha, hpU⟩

end HodgeAtoms.Stack
