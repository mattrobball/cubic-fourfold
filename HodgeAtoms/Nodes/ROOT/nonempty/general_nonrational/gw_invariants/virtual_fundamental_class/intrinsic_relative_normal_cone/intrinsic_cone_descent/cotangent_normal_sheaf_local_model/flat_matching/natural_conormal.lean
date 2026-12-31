module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_model_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.chart_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_arrow
public noncomputable section
open HodgeAtoms.Stack.CotangentLocal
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
theorem chartNatural_conormal_value {R : CommRingCat.{0}} {U P : Scheme.{0}} [P.Over (Spec R)]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (E : SheafOfModules.{1} (ringCatSheaf (EtaleRing P)))
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P E)
    (t : P.relativeDifferentials R ⟶ Ω) :
    let N := (Scheme.Modules.pullback i).obj Ω
    let EU := SheafOfModules.{1} (ringCatSheaf (EtaleRing U))
    ∀ (hG : N.IsQuasicoherent),
    let V : QuasicoherentSheaf U := ⟨N, hG⟩
    ∀ (δ : i.conormal ⟶ V),
    δ.hom = (existsOrdinaryConormalDifferential (R := R) i).exists.choose ≫ (Scheme.Modules.pullback i).map t →
    ∀ (T : QuasicoherentSheaf U ⥤ EU)
      (ρ : ∀ L : QuasicoherentSheaf U, uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
        schemeEtaleZariskiModulePresheaf U (T.obj L)),
    IsNaturalZariskiModel U T ρ →
    let conormalIso := i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} U.ringCatSheaf.obj i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      ∀ (m : uliftModulePresheaf.{1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf U (T.obj i.conormal)),
    HEq m.hom (conormalLift ≫ (ρ i.conormal).hom) →
    let M := T.obj i.conormal
    let G := T.obj V
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    ∀ (μ : (modulePullback _ _ g).obj E ⟶ G),
    isChartModulePullbackMap i Ω E G model (ρ V) μ →
    ∀ (W : P.Opens) (x : Γ(i.ker.sheaf,W)),
    let Y := OpenAt U (i ⁻¹ᵁ W)
    let q := (exists_chartPullbackPoint i W).choose
    let y := t.app W ((P.universalDerivation R).d (i.ker.sheafι.app W x))
    let _d := (existsOrdinaryConormalDifferential (R := R) i).exists.choose ≫ (Scheme.Modules.pullback i).map t
    (μ.val.app (op Y)).hom (modulePullbackPointValue g E q
      (cast (etaleZariskiDirectImage_obj_eq_top P E W) (model.hom.app (op W) (ULift.up y)))) =
    ((T.map δ).val.app (op Y)).hom
      (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
        (m.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))) := by
  intro N EU hG V δ hd T ρ hn conormalIso conormalLift m hm M G g μ hμ W x Y q y d
  let rU := ρ V
  have hL := chartPullbackPoint_model_canonical i Ω E G model rU μ hμ W y
  let A := i ⁻¹ᵁ W
  let s := i.pullbackSections i.ker.sheaf W x
  let a := (conormalIso.hom.val.app (op A)).hom s
  have he := hn.commutes δ A a
  have hr : m.hom.app (op A) (ULift.up s) =
      (ρ i.conormal).hom.app (op A) (ULift.up a) := by
    rw [eq_of_heq hm]
    rfl
  have hc := etaleZariskiDirectImage_map_app_cast_open U (T.map δ) A
    (cast (etaleZariskiDirectImage_obj_eq_top U M A) (m.hom.app (op A) (ULift.up s)))
  rw [hr] at hc
  simp only [cast_eq] at hc
  have h₃ := congrArg (cast (etaleZariskiDirectImage_obj_eq_top U G A)) (hc.symm.trans he)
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
  have hda : (δ.hom.val.app (op A)).hom a = i.pullbackSections Ω W y := by
    rw [hd]
    exact hsecv
  have ha := congrArg (fun s => cast (etaleZariskiDirectImage_obj_eq_top U G A)
    ((ρ V).hom.app (op A) (ULift.up s))) hda
  rw [hr]
  exact hL.trans (ha.symm.trans (by simpa only [cast_cast, cast_eq] using h₃.symm))
end HodgeAtoms.Stack
