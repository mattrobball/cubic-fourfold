module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.native_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.liftQC
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_qcPresheaf {U : Scheme.{0}}
    {E : DifferentialStackModules (schemeStack U)}
    {N : U.Modules} (b : uliftModulePresheaf.{1} U.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf U E) :
    Nonempty ((nativeZariskiPresheafLift U).obj N ≅ ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).obj E).val) := by
  let ε := etaleZariskiRingedToposMorphism U
  let Z := (Sheaf.moduleDirectImage ε).obj E
  let P := (nativeZariskiPresheafLift U).obj N
  let e : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
  let τ := Functor.whiskerLeft e.inverse.op ((PresheafOfModules.toPresheaf _).map b.hom)
  let m : P ⟶ Z.val :=
    PresheafOfModules.homMk τ (fun W r x =>
      (b.hom.app (e.inverse.op.obj W)).hom.map_smul r.down x)
  have hm : IsIso m := by
    refine Stacks.PresheafOfModules.isIso_of_forall_isIso_app m fun V => ?_
    exact (ConcreteCategory.isIso_iff_bijective (m.app V)).2
      (ConcreteCategory.bijective_of_isIso (τ.app V))
  exact ⟨asIso m⟩

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_qcLift {U : Scheme.{0}} (N : U.Modules)
    (Z : SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} U).1))
    (m : (nativeZariskiPresheafLift U).obj N ≅ Z.val) :
    Nonempty ((nativeZariskiModuleLift U).obj N ≅ Z) := by
  let P := (nativeZariskiPresheafLift U).obj N
  let R := (zariskiLiftedCommRingSheaf.{0,1} U).1
  let M := (nativeZariskiModuleLift U).obj N
  have := nativeZariskiLift_unit_isIso U N
  let l : P ≅ M.val := (asIso ((PresheafOfModules.sheafificationAdjunction.{1}
        (𝟙 (ringCatSheaf R).obj)).unit.app P)).trans
      ((Stacks.PresheafOfModules.restrictScalarsId (R := (ringCatSheaf R).obj)).app M.val)
  exact ⟨(SheafOfModules.forget (ringCatSheaf R)).preimageIso (X := M) (Y := Z) (l.symm ≪≫ m)⟩

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_qcModel {U : Scheme.{0}}
    {E : DifferentialStackModules (schemeStack U)} (hE : E.IsQuasicoherent)
    {N : U.Modules} (b : uliftModulePresheaf.{1} U.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf U E) :
    Nonempty ((normalChartEtaleModule U).obj N ≅ E) := by
  let ε := etaleZariskiRingedToposMorphism U
  let Z := (Sheaf.moduleDirectImage ε).obj E
  obtain ⟨m⟩ := coneSpecialization_qcPresheaf b
  obtain ⟨i⟩ := coneSpecialization_qcLift N Z m
  have hc := etaleZariskiQcCounitIsIso U E hE
  exact ⟨(Sheaf.modulePullback.{1} _ _ ε).mapIso i ≪≫
    @asIso _ _ _ _ _ hc⟩

end HodgeAtoms.Stack
