module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.gluing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.transport_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.chart_sections
/-!
# Gluing the chart models of a pulled-back module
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

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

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

-- Keep the chart and transport expressions on the same finite-limit instance.
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency true
section
attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
  inducedEtaleRingedToposMorphism
/-- Along a triangle of scheme charts over X the model comparison takes
restriction of sections to the mate of the inverse pullback cell. -/
theorem chartPullbackModels_restrict
    {Z U V : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (N : Z.Modules)
    (A : DifferentialStackModules (schemeStack Z))
    (modelZ : uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf Z A)
    (uMap : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (gU : U ⟶ Z)
    (eComp : Cell(schemeStack U, schemeStack Z;
      uMap.vcomp (algebraicSpaceStackMap g), schemeStackMap gU))
    (v : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace X)) (h : V ⟶ U)
    (μ : Cell(schemeStack V, ofAlgSpace X; v, (schemeStackMap h).vcomp uMap))
    (gV : V ⟶ Z) (hg : h ≫ gU = gV)
    (eV : Cell(schemeStack V, schemeStack Z;
      v.vcomp (algebraicSpaceStackMap g), schemeStackMap gV)) :
    let hX := algebraicSpace_isDeligneMumford X
    let B := dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Z) hP fP A)
    let MU := (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism uMap hX (SDM U))).obj B
    let MV := (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism v hX (SDM V))).obj B
    let Φ : (Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).obj MU ⟶ MV :=
      (etalePullbackCell (Y := schemeStack U) (Z := schemeStack V) hX (SDM U) (SDM V) uMap (schemeStackMap h) μ).inv.app B
    ∀ (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj ((Scheme.Modules.pullback gU).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U (MU))
    (_hrU : ∃ c : (Sheaf.modulePullback.{u+1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Z) (SDM U))).obj A ⟶
        MU,
      HEq c (chartPullbackComparisonHom hP fP X r g eg A uMap gU eComp) ∧
      isChartModulePullbackMap gU N A _ modelZ rU c)
    (rV : uliftModulePresheaf.{u+1} V.ringCatSheaf.obj ((Scheme.Modules.pullback gV).obj N).val ≅
      schemeEtaleZariskiModulePresheaf V (MV))
    (_hrV : ∃ c : (Sheaf.modulePullback.{u+1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap gV) (SDM Z) (SDM V))).obj A ⟶
        MV,
      HEq c (chartPullbackComparisonHom hP fP X r g eg A v gV eV) ∧
      isChartModulePullbackMap gV N A _ modelZ rV c)
    (x : Γ((Scheme.Modules.pullback gU).obj N, ⊤)),
    rV.hom.app (op ⊤) (ULift.up (Scheme.Modules.bigSectionsRestrict N
        (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hg) x)) =
      chartMateSection h
        ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ)
        ⊤ (rU.hom.app (op ⊤) (ULift.up x)) := by
  intro hX B MU MV Φ rU hrU rV hrV x
  subst gV
  obtain ⟨cU, hcu, hu⟩ := hrU
  obtain ⟨cV, hcv, hv⟩ := hrV
  have eu := eq_of_heq hcu
  have ev := eq_of_heq hcv
  subst cU
  subst cV
  have hp := chartPullbackComparisonHom_arrow hP fP X r g eg A uMap gU eComp v h μ eV
  dsimp only at hp
  erw [etalePullbackCell_modulePullback (X := schemeStack Z) (Y := schemeStack U) (Z := schemeStack V) (SDM Z) (SDM U) (SDM V), Category.assoc] at hp
  have hh := chartPullbackModels_compat h gU N A MU MV modelZ rU rV _ _ Φ hu hv hp x
  exact hh

end

set_option backward.isDefEq.respectTransparency false
/-- The Zariski models of the pullbacks of an étale module to all scheme charts of an algebraic
space glue to an identification with the quasi-coherent pullback. -/
theorem exists_iso_of_chartPullbackModels
    {Z : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A : DifferentialStackModules (schemeStack Z))
    (modelZ : uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf Z A)
    (eComp : ∀ U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object),
      Cell(schemeStack U.U, schemeStack Z; U.toX.vcomp (algebraicSpaceStackMap g),
        schemeStackMap (schemeChartToBase U (algebraicSpaceStackMap g))))
    (rU : ∀ U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object),
      uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj ((Scheme.Modules.pullback
          (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val ≅
        schemeEtaleZariskiModulePresheaf U.U
          (dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U.U) U.toX
            (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
              (dmModulePullbackObj (SDM Z) hP fP A))))
    (hrU : ∀ U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object),
      ∃ c : (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism
            (schemeStackMap (schemeChartToBase U (algebraicSpaceStackMap g)))
            (SDM Z) (SDM U.U))).obj A ⟶
          dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U.U) U.toX
            (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
              (dmModulePullbackObj (SDM Z) hP fP A)),
        HEq c (chartPullbackComparisonHom hP fP X r g eg A U.toX _ (eComp U)) ∧
        isChartModulePullbackMap (schemeChartToBase U (algebraicSpaceStackMap g)) N A _ modelZ
          (rU U) c) :
    ∃ e : (restrictModuleToSchemeCharts X).obj
          (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
            (dmModulePullbackObj (SDM Z) hP fP A)) ≅
        quasiCoherentPullback X Z g N hN,
      ∀ U, isChartPullbackSectionAgreement X g N hN _ e U (rU U) := by
  let M := dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
    (dmModulePullbackObj (SDM Z) hP fP A)
  refine exists_iso_of_chartSectionTransport X g N hN M rU ?_
  intro V U f s x hx
  have hg := chartRealizationRestrictionBaseCompatibility _ Z (op U) (op V) f.op
    (HodgeAtoms.Stack.ofPresheafHom g.hom)
  have hr := chartPullbackModels_restrict hP fP X r g eg N A modelZ U.toX (schemeChartToBase U (algebraicSpaceStackMap g)) (eComp U)
    V.toX (AlgSpace.ofScheme.preimage (V.chart.inv ≫ f.hom.φ ≫ U.chart.hom)) (chartArrowToXCell f).symm (schemeChartToBase V (algebraicSpaceStackMap g)) hg (eComp V) (rU U) (hrU U) (rU V) (hrU V) x.down
  have hq := congrArg (fun y => (rU V).hom.app (op ⊤) (ULift.up y))
    (quasiCoherentPullback_val_map Z g N hN f x)
  have hc : ∀ {C D E : Type (u+1)} (e : D = E) (t : C → D) (a b : C) (y : E),
      a = b → cast e (t b) = y → t a = cast e.symm y := by
    rintro C D E rfl t a b y rfl ht
    exact ht
  have ht := etaleSectionPullbackPub_chartArrow_compat (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r (dmModulePullbackObj (SDM Z) hP fP A)) f s
  dsimp only [M, quasiCoherentPullbackSectionAtChart] at ht hx hr
  have hy := hc _ (chartMateSection _ _ ⊤) _ _ _ hx ht
  have he := hr.trans hy
  exact hq.trans he

end HodgeAtoms.Stack
