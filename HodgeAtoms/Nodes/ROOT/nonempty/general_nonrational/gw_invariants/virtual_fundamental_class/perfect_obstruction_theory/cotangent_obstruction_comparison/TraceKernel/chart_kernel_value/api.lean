module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction


/-- In the Zariski model of a square-zero conormal module the kernel
inclusion takes a pulled ideal section to its underlying ring section. -/
theorem traceKernel_chart_kernel_value {U P : Scheme.{u}} (i : U ⟶ P)
    (hi : IsSquareZeroThickening i)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))] :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let gi₀ := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let Q₀ := cotangentKernelInQuotientRing.{u + 1} gi₀.structureMap
    let A₀ := (Sheaf.ringedInverseImage gi₀.geometric).obj (EtaleRing P)
    let inverseImage₀ : Sheaf.RingedToposMorphism (EtaleRing P) A₀ := ⟨gi₀.geometric, 𝟙 A₀⟩
    let F₀ := Sheaf.modulePullback.{u+1} _ _ inverseImage₀
    let G₀ := Sheaf.modulePullback.{u+1} _ _ gi₀
    let IE₀ := (normalChartEtaleModule P).obj i.ker.sheaf
    ∀ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf P IE₀)
      (k : F₀.obj IE₀ ≅ cotangentKernelInSourceRing.{u+1} gi₀.structureMap)
      (m : G₀.obj IE₀ ⟶ Q₀),
      isChartEtaleModuleComparison P i.ker.sheaf IE₀ rP (𝟙 _) →
      isChartCotangentKernelComparison i k → isChartConormalModuleMap i k m →
      ∀ (model : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U Q₀),
      isChartModulePullbackMap i i.ker.sheaf IE₀ Q₀ rP model m →
      ∀ (W : P.Opens) (x : Γ(i.ker.sheaf, W)),
      let p := (exists_chartPullbackPoint i W).choose
      let inclusion := (cotangentSquareZeroKernel_existsUnique gi₀.structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
      (inclusion.val.app (op (OpenAt U (i ⁻¹ᵁ W)))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U Q₀ (i ⁻¹ᵁ W))
          (model.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))) =
        cotangentPulledBackRingSections gi₀.geometric (𝟙 _) p
          (((Sheaf.moduleDirectImageRingMap (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x))) := by
  intro hP hU gi₀ Q₀ A₀ inverseImage₀ F₀ G₀ IE₀ rP k m hE hk hm model hpb W x p inclusion
  let x_et : IE₀.val.obj (op (OpenAt P W)) :=
    cast (etaleZariskiDirectImage_obj_eq_top P IE₀ W) (rP.hom.app (op W) (ULift.up x))
  let s := (k.hom.val.app (op (OpenAt U (i ⁻¹ᵁ W)))).hom
    (modulePullbackPointValue inverseImage₀ IE₀ p x_et)
  have hs := cotangentKernelValue_of_isChartCotangentKernelComparison i rP k hE hk W x p
  have hmod := chartPullbackPoint_model_canonical i i.ker.sheaf IE₀ Q₀ rP model m hpb W x
  have hcl := cotangentKernelClass_of_isChartConormalModuleMap i k m hm p x_et
  have hz := (cotangentSquareZeroKernel_existsUnique gi₀.structureMap
    (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose_spec.1
    (OpenAt U (i ⁻¹ᵁ W)) s
  refine (congrArg ((inclusion.val.app (op (OpenAt U (i ⁻¹ᵁ W)))).hom)
    (hmod.symm.trans hcl)).trans ?_
  exact hz.trans hs

end HodgeAtoms.Stack
