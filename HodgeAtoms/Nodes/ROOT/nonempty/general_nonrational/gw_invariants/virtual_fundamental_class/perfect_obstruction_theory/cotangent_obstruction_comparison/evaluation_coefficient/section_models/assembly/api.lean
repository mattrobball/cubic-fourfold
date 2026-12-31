module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.chart_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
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

/-- Casting sections of the restricted module to the original chart preserves sums. -/
theorem restrictModuleToSchemeCharts_cast_add (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X)
    (x y : ((restrictModuleToSchemeCharts X).obj M).val.obj (op U)) :
    cast (restrictModuleToSchemeCharts_obj_eq X M U) (x + y) =
      cast (restrictModuleToSchemeCharts_obj_eq X M U) x +
      cast (restrictModuleToSchemeCharts_obj_eq X M U) y := by
  rfl

/-- The direct image identification on the top open preserves sums. -/
theorem etaleZariskiDirectImage_add_top (P : Scheme.{u})
    (M : DifferentialStackModules (schemeStack P)) (x y : M.val.obj (op (TopChart P))) :
    cast (etaleZariskiDirectImage_obj_eq_top P M ⊤).symm (x + y) =
      ((cast (etaleZariskiDirectImage_obj_eq_top P M ⊤).symm x :
         (schemeEtaleZariskiModulePresheaf P M).obj (op ⊤)) +
        (cast (etaleZariskiDirectImage_obj_eq_top P M ⊤).symm y :
          (schemeEtaleZariskiModulePresheaf P M).obj (op ⊤))) := by
  exact (etaleZariskiDirectImage_add P M (op (AsSmall.up.obj ⊤)) x y).symm

/-- The scalar law for top transport, read in the Zariski carrier. -/
theorem chartTopTransport_smul (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X)
    (a : (O X).obj.obj (op U)) (s : M.val.obj (op U.object)) :
    let MU := (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M
    let F := etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)
      M U.object (TopChart U.U) (chartTopSectionPair X U)
    cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm
        (F (chartRingSection (ofAlgSpace X) U.object a • s)) =
      schemeChartRingEquiv X U a •
        (cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm (F s) :
          (schemeEtaleZariskiModulePresheaf U.U MU).obj (op ⊤)) := by
  intro MU F
  exact (Equiv.cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤)).symm_apply_eq.mpr
    (etaleSectionPullbackPub_chartTop_smul X M U a s)

/-- Top section transport is additive. -/
theorem chartTopTransport_add (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X) :
    let MU := (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M
    let L := ((restrictModuleToSchemeCharts X).obj M).val.obj (op U)
    let T := (schemeEtaleZariskiModulePresheaf U.U MU).obj (op ⊤)
    let p : L → T := fun s => cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm
      (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)
        M U.object (TopChart U.U) (chartTopSectionPair X U)
        (cast (restrictModuleToSchemeCharts_obj_eq X M U) s))
    ∀ x y, p (x + y) = p x + p y := by
  intro MU L T p x y
  unfold p
  rw [restrictModuleToSchemeCharts_cast_add, etaleSectionPullbackPub_add]
  exact etaleZariskiDirectImage_add_top U.U MU _ _

/-- Top section transport is bijective and respects chart scalars. -/
theorem chartTopTransportLinear (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X) :
    let MU := (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M
    let L := ((restrictModuleToSchemeCharts X).obj M).val.obj (op U)
    let T := (schemeEtaleZariskiModulePresheaf U.U MU).obj (op ⊤)
    let p : L → T := fun s => cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm
      (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)
        M U.object (TopChart U.U) (chartTopSectionPair X U)
        (cast (restrictModuleToSchemeCharts_obj_eq X M U) s))
    Function.Bijective p ∧
    ∀ (a : (O X).obj.obj (op U)) (x : L),
      p (a • x) = schemeChartRingEquiv X U a • p x := by
  intro MU L T p
  have hp : Function.Bijective p :=
    (Equiv.cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm).bijective.comp
      ((etaleSectionPullbackPub_chartTop_bijective X M U).comp
        (Equiv.cast (restrictModuleToSchemeCharts_obj_eq X M U)).bijective)
  have ps : ∀ (a : (O X).obj.obj (op U)) (x : L),
      p (a • x) = schemeChartRingEquiv X U a • p x := by
    intro a x
    obtain ⟨s, rfl⟩ := (Equiv.cast (restrictModuleToSchemeCharts_obj_eq X M U).symm).surjective x
    change p (a • cast (restrictModuleToSchemeCharts_obj_eq X M U).symm s) = _
    rw [restrictModuleToSchemeCharts_smul]
    unfold p
    rw [cast_cast]
    exact chartTopTransport_smul X M U a s
  exact ⟨hp, ps⟩

/-- Top section model is additive, bijective and respects chart scalars. -/
theorem chartTopModelLinear {Z : Scheme.{u}} (X : AlgSpace.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X)
    (rU : uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U.U
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M)) :
    let MU := (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M
    let R := (quasiCoherentPullback X Z g N hN).val.obj (op U)
    let T := (schemeEtaleZariskiModulePresheaf U.U MU).obj (op ⊤)
    let q : R → T := fun t => rU.hom.app (op ⊤)
      (quasiCoherentPullbackSectionAtChart X Z g N hN U t)
    Function.Bijective q ∧
    (∀ x y, q (x + y) = q x + q y) ∧
    ∀ (a : (O X).obj.obj (op U)) (x : R),
      q (a • x) = schemeChartRingEquiv X U a • q x := by
  intro MU R T q
  have hq : Function.Bijective q := by
    let i : T → R := fun t => ULift.up ((rU.inv.app (op ⊤)) t).down
    exact Function.bijective_iff_has_inverse.mpr ⟨i,
      fun x => congrArg (fun k => k.app (op ⊤)
        (quasiCoherentPullbackSectionAtChart X Z g N hN U x)) rU.hom_inv_id,
      fun x => congrArg (fun k => k.app (op ⊤) x) rU.inv_hom_id⟩
  have qa : ∀ x y, q (x + y) = q x + q y := fun x y =>
    (rU.hom.app (op ⊤)).hom.map_add (quasiCoherentPullbackSectionAtChart X Z g N hN U x)
      (quasiCoherentPullbackSectionAtChart X Z g N hN U y)
  have qs : ∀ (a : (O X).obj.obj (op U)) (x : R),
      q (a • x) = schemeChartRingEquiv X U a • q x := by
    intro a x
    unfold q quasiCoherentPullbackSectionAtChart
    refine Eq.trans (congrArg (fun m => rU.hom.app (op ⊤) (ULift.up m))
      (quasiCoherentPullback_smul Z g N hN (W := U) a x.down)) ?_
    exact (rU.hom.app (op ⊤)).hom.map_smul (schemeChartRingEquiv X U a) (ULift.up x.down)
  exact ⟨hq, qa, qs⟩

/-- Two bijections respecting addition and the same change of scalars induce a
linear isomorphism of their sources. -/
theorem isoOfCommonSemilinear {A B : Type*} [Ring A] [Ring B]
    (L R : ModuleCat.{u + 1} A) (T : ModuleCat.{u + 1} B) (σ : A → B)
    (p : L → T) (q : R → T)
    (hp : Function.Bijective p) (pa : ∀ x y, p (x + y) = p x + p y)
    (ps : ∀ (a : A) (x : L), p (a • x) = σ a • p x)
    (hq : Function.Bijective q) (qa : ∀ x y, q (x + y) = q x + q y)
    (qs : ∀ (a : A) (x : R), q (a • x) = σ a • q x) :
    ∃ e : L ≅ R, ∀ x : L, q (e.hom x) = p x := by
  let e := (Equiv.ofBijective p hp).trans (Equiv.ofBijective q hq).symm
  have he : ∀ x, q (e x) = p x := fun x => (Equiv.ofBijective q hq).apply_symm_apply (p x)
  let l : L ≃ₗ[A] R :=
    { e with
      map_add' := by
        intro x y
        exact hq.1 (((he (x + y)).trans (pa x y)).trans
          ((congrArg₂ (· + ·) (he x) (he y)).symm.trans (qa (e x) (e y)).symm))
      map_smul' := by
        intro a x
        exact hq.1 (((he (a • x)).trans (ps a x)).trans
          ((congrArg (fun t : T => σ a • t) (he x)).symm.trans
            (qs a (e x)).symm)) }
  exact ⟨l.toModuleIso, he⟩

/-- On a single chart the top-section comparison determines a linear isomorphism. -/
theorem chartSectionTransportIso {Z : Scheme.{u}} (X : AlgSpace.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X)
    (rU : uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U.U
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M)) :
    ∃ e : ((restrictModuleToSchemeCharts X).obj M).val.obj (op U) ≅
        (quasiCoherentPullback X Z g N hN).val.obj (op U),
      ∀ s : M.val.obj (op U.object),
        rU.hom.app (op ⊤) (quasiCoherentPullbackSectionAtChart X Z g N hN U
          (e.hom (cast (restrictModuleToSchemeCharts_obj_eq X M U).symm s))) =
        cast (etaleZariskiDirectImage_obj_eq_top U.U
          ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M) ⊤).symm
          (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)
            M U.object (TopChart U.U) (chartTopSectionPair X U) s) := by
  let MU := (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M
  let L := ((restrictModuleToSchemeCharts X).obj M).val.obj (op U)
  let R := (quasiCoherentPullback X Z g N hN).val.obj (op U)
  let T := (schemeEtaleZariskiModulePresheaf U.U MU).obj (op ⊤)
  let p : L → T := fun s => cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm
    (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)
      M U.object (TopChart U.U) (chartTopSectionPair X U)
      (cast (restrictModuleToSchemeCharts_obj_eq X M U) s))
  let q : R → T := fun t => rU.hom.app (op ⊤)
    (quasiCoherentPullbackSectionAtChart X Z g N hN U t)
  have hp := chartTopTransportLinear X M U
  have pa := chartTopTransport_add X M U
  have hq := chartTopModelLinear X g N hN M U rU
  obtain ⟨e, he⟩ := isoOfCommonSemilinear L R T (schemeChartRingEquiv X U) p q
    hp.1 pa hp.2 hq.1 hq.2.1 hq.2.2
  refine ⟨e, fun s => ?_⟩
  have h := he (cast (restrictModuleToSchemeCharts_obj_eq X M U).symm s)
  unfold p at h
  rw [cast_cast] at h
  exact h

end HodgeAtoms.Stack
