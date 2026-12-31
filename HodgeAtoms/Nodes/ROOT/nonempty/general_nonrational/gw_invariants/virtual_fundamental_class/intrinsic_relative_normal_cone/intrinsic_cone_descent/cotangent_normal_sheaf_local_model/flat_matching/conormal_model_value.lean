module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_model_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.chart_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections.api
public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option backward.isDefEq.respectTransparency false in
theorem chartConormal_model_value {R : CommRingCat.{u}} {U P : Scheme.{u}} [P.Over (Spec R)]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (E : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (model : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P E)
    (t : P.relativeDifferentials R ⟶ Ω) :
    let N := (Scheme.Modules.pullback i).obj Ω
    let F := normalChartEtaleModule U
    let G := F.obj N
    let M := F.obj i.conormal.obj
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    ∀ (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf U G)
      (μ : (modulePullback _ _ g).obj E ⟶ G)
      (r : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M),
    isChartEtaleModuleComparison U N G rU (𝟙 G) →
    isChartModulePullbackMap i Ω E G model rU μ →
    isChartEtaleModuleComparison U _ M r (F.map i.conormalObjIsoPullbackKer.inv) →
    ∀ (W : P.Opens) (x : Γ(i.ker.sheaf,W)),
    let Y := OpenAt U (i ⁻¹ᵁ W)
    let q := (exists_chartPullbackPoint i W).choose
    let y := t.app W ((P.universalDerivation R).d (i.ker.sheafι.app W x))
    let d := (existsOrdinaryConormalDifferential (R := R) i).exists.choose ≫ (Scheme.Modules.pullback i).map t
    (μ.val.app (op Y)).hom (modulePullbackPointValue g E q
      (cast (etaleZariskiDirectImage_obj_eq_top P E W) (model.hom.app (op W) (ULift.up y)))) =
    ((F.map d).val.app (op Y)).hom
      (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
        (r.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))) := by
  intro N F G M g rU μ r hU' hμ hr W x Y q y d
  have hL := chartPullbackPoint_model_canonical i Ω E G model rU μ hμ W y
  have hcomp : F.map i.conormalObjIsoPullbackKer.inv ≫ F.map d =
      F.map (i.conormalObjIsoPullbackKer.inv ≫ d) ≫ 𝟙 G := by
    rw [← Functor.map_comp, Category.comp_id]
  have h₃ := chartEtaleModel_map_section U (i.conormalObjIsoPullbackKer.inv ≫ d) r rU
    (F.map i.conormalObjIsoPullbackKer.inv) (𝟙 G) hr hU' (F.map d) hcomp (i ⁻¹ᵁ W)
    (i.pullbackSections i.ker.sheaf W x)
  have hsec : Scheme.Modules.Hom.app (i.conormalObjIsoPullbackKer.inv ≫ d) (i ⁻¹ᵁ W)
        (i.pullbackSections i.ker.sheaf W x) =
      i.pullbackSections Ω W y := by
    dsimp only [d, y]
    simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
    rw [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
      ordinaryConormalDifferential_app_pullbackSections (R := R) i W x]
    exact Scheme.Hom.pullbackSections_naturality i (P.relativeDifferentials R) W t
      ((P.universalDerivation R).d (i.ker.sheafι.app W x))
  have hsecv : ((i.conormalObjIsoPullbackKer.inv ≫ d).val.app (op (i ⁻¹ᵁ W))).hom
        (i.pullbackSections i.ker.sheaf W x) =
      i.pullbackSections Ω W y := hsec
  have hcast := congrArg (fun s => cast (etaleZariskiDirectImage_obj_eq_top U G (i ⁻¹ᵁ W))
    (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up s))) hsecv
  exact hL.trans (hcast.symm.trans h₃.symm)
end HodgeAtoms.Stack
