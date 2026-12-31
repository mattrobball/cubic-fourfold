module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.assembly.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_pullback_compat_aux2
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

/-- The transport in the agreement law is the evaluation of the ordinary pullback unit. -/
theorem chartEtaleSectionTransport_eq_pub (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X)
    (W : AlgebraicSpaceEtaleObject (schemeStack U.U).toSchPseudofunctor)
    (s : M.val.obj (op U.object))
    (p : ((sectionPairFunctor U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)).obj
      U.object).obj.obj (op W)) :
    HEq (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U) M
        U.object W p s) (chartEtaleSectionTransport X M U W s p) := by
  unfold chartEtaleSectionTransport etaleSectionPullbackPub
  exact etaleSectionPullback_heq_unitEval (algebraicSpace_isDeligneMumford X)
    (SDM U.U) U.toX M U.object W p s

/-- A Zariski section represented by an étale section over the top open evaluates to it. -/
theorem chartZariskiSection_cast (P : Scheme.{u}) (M : DifferentialStackModules (schemeStack P))
    (x : M.val.obj (op (TopChart P)))
    (t : (schemeEtaleZariskiModulePresheaf P M).obj (op ⊤))
    (ht : t = cast (etaleZariskiDirectImage_obj_eq_top P M ⊤).symm x)
    {Y : Type (u + 1)} {y : Y} (hy : HEq x y) :
    let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying
      (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P))
    HEq ((D.hom.app M).hom.app (op (AsSmall.equiv.functor.obj (⊤ : P.Opens))) t) y := by
  exact (chartZariskiSection_value P M t).trans ((heq_of_eq ht).trans
    ((cast_heq (etaleZariskiDirectImage_obj_eq_top P M ⊤).symm x).trans hy))

/-- The direct-image comparison of a section equal to the transported top value
recovers the transport used in the chart agreement law. -/
theorem chartTopTransport_value (X : AlgSpace.{u}) (M : DifferentialStackModules (ofAlgSpace X))
    (U : Charts X) (s : M.val.obj (op U.object)) :
    let MU := (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M
    let epsChart := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U.U
    let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying epsChart)
    ∀ t : (schemeEtaleZariskiModulePresheaf U.U MU).obj (op ⊤),
      t = cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm
        (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U) M
          U.object (TopChart U.U) (chartTopSectionPair X U) s) →
      HEq ((D.hom.app MU).hom.app (op (AsSmall.equiv.functor.obj (⊤ : U.U.Opens))) t)
        (chartEtaleSectionTransport X M U (TopChart U.U) s (chartTopSectionPair X U)) := by
  intro MU epsChart D t ht
  have hu := chartEtaleSectionTransport_eq_pub X M U (TopChart U.U) s (chartTopSectionPair X U)
  exact chartZariskiSection_cast U.U MU _ t ht hu

/-- The canonical top-pair value of a chart map gives agreement on that chart. -/
theorem chartPullbackSectionAgreement_of_value {Z : Scheme.{u}} (X : AlgSpace.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (M : DifferentialStackModules (ofAlgSpace X))
    (I : (restrictModuleToSchemeCharts X).obj M ≅ quasiCoherentPullback X Z g N hN)
    (U : Charts X)
    (rU : uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U.U
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M))
    (he : ∀ s : M.val.obj (op U.object),
      rU.hom.app (op ⊤) (quasiCoherentPullbackSectionAtChart X Z g N hN U
        (I.hom.val.app (op U) (cast (restrictModuleToSchemeCharts_obj_eq X M U).symm s))) =
      cast (etaleZariskiDirectImage_obj_eq_top U.U
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M) ⊤).symm
        (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U) M
          U.object (TopChart U.U) (chartTopSectionPair X U) s)) :
    isChartPullbackSectionAgreement X g N hN M I U rU := by
  refine ⟨chartTopSectionPair X U, heq_of_eq (chartTopSectionPair_fst X U), ?_⟩
  intro s s' hs
  have hs' : s' = cast (restrictModuleToSchemeCharts_obj_eq X M U).symm s :=
    eq_of_heq (hs.symm.trans (cast_heq _ s).symm)
  have hv := chartTopTransport_value X M U s _ (he s)
  subst s'
  exact hv

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave true
/-- Chartwise top-section transport glues when agreement is preserved by restriction. -/
theorem exists_iso_of_chartSectionTransport {Z : Scheme.{u}} (X : AlgSpace.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (M : DifferentialStackModules (ofAlgSpace X))
    (rU : ∀ U : Charts X, uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U.U
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M)) :
    let Q := quasiCoherentPullback X Z g N hN
    let T := fun U : Charts X => (schemeEtaleZariskiModulePresheaf U.U
      ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M)).obj (op ⊤)
    let q := fun (U : Charts X) (x : Q.val.obj (op U)) =>
      (rU U).hom.app (op ⊤) (quasiCoherentPullbackSectionAtChart X Z g N hN U x)
    let p : ∀ U : Charts X, M.val.obj (op U.object) → T U := fun U s =>
      cast (etaleZariskiDirectImage_obj_eq_top U.U
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M) ⊤).symm
        (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U) M
          U.object (TopChart U.U) (chartTopSectionPair X U) s)
    (∀ (V U : Charts X) (f : V ⟶ U) (s : M.val.obj (op U.object)) (x : Q.val.obj (op U)),
      q U x = p U s → q V (Q.val.map f.op x) = p V (M.val.map f.hom.op s)) →
    ∃ e : (restrictModuleToSchemeCharts X).obj M ≅ Q,
      ∀ U, isChartPullbackSectionAgreement X g N hN M e U (rU U) := by
  intro Q T q p hn
  let L := (restrictModuleToSchemeCharts X).obj M
  choose e he using fun U : Charts X => chartSectionTransportIso X g N hN M U (rU U)
  have nat : ∀ (V U : Charts X) (f : V ⟶ U) (s : L.val.obj (op U)),
      (e V).hom (L.val.map f.op s) = Q.val.map f.op ((e U).hom s) := by
    intro V U f s
    obtain ⟨x, rfl⟩ := (Equiv.cast (restrictModuleToSchemeCharts_obj_eq X M U).symm).surjective s
    apply (chartTopModelLinear X g N hN M V (rU V)).1.1
    exact (congrArg (fun z => q V ((e V).hom z)) (restrictModuleToSchemeCharts_map_apply X M f x)).trans
      ((he V _).trans (hn V U f x _ (he U x)).symm)
  let E : L.val ≅ Q.val := PresheafOfModules.isoMk (fun W => e W.unop) (by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun s => nat V.unop U.unop f.unop s)
  let I : L ≅ Q := ⟨⟨E.hom⟩, ⟨E.inv⟩, SheafOfModules.hom_ext E.hom_inv_id,
    SheafOfModules.hom_ext E.inv_hom_id⟩
  exact ⟨I, fun U => chartPullbackSectionAgreement_of_value X g N hN M I U (rU U) (he U)⟩

end HodgeAtoms.Stack
