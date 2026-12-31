module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.def.iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pushforward_eq_of_obj_eq
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- Target isomorphism invariance of the genus-zero primary correlator. -/
theorem primaryCorrelator_targetIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y'.over) ℂ) :
    let eTop := complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    primaryCorrelator Y n β (fun i => ordinaryCohomologyPullback ℂ eTop.hom (α i)) =
      primaryCorrelator Y' n (IntegralKronecker.integralHomologyMap 2 eTop β) α := by
  classical
  intro eTop
  let eTop' : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint Y'.over) :=
    complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
  let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
  let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
    IntegralKronecker.integralHomologyMap 2 eTop β
  let M := stableMapDMRealization Y n β
  let M' := stableMapDMRealization Y' n β'
  let Yn := schemePower Y.over n
  let Yn' := schemePower Y'.over n
  let pow : Yn ⟶ Yn' :=
    schemePowerLift Y'.over n (fun i =>
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) : Yn ⟶ Y.over) ≫ eO)
  let powTop : TopCat.of (ComplexPoint Yn) ⟶ TopCat.of (ComplexPoint Yn') :=
    complexAnalytification.map pow
  let pY (i : Fin n) : Yn ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)
  let pY' (i : Fin n) : Yn' ⟶ Y'.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) i)
      (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) i)
  let projY (i : Fin n) : TopCat.of (ComplexPoint Yn) ⟶ TopCat.of (ComplexPoint Y.over) :=
    complexAnalytification.map (pY i)
  let projY' (i : Fin n) : TopCat.of (ComplexPoint Yn') ⟶ TopCat.of (ComplexPoint Y'.over) :=
    complexAnalytification.map (pY' i)
  have schemePowerLift_proj : ∀ {Z T : Over (Spec (.of ℂ))} (n : ℕ)
      (f : Fin n → (T ⟶ Z)) (i : Fin n),
      schemePowerLift Z n f ≫
        (Over.homMk (WidePullback.π (fun _ : Fin n => Z.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Z.hom) i) : schemePower Z n ⟶ Z) = f i := by
    intro Z T n f i
    apply Over.OverMorphism.ext
    change WidePullback.lift T.hom (fun j => (f j).left) (fun j => Over.w (f j)) ≫
      WidePullback.π (fun _ : Fin n => Z.hom) i = (f i).left
    rw [WidePullback.lift_π]
  have schemePowerLift_id : ∀ {Z : Over (Spec (.of ℂ))} (n : ℕ),
      schemePowerLift Z n (fun i =>
        (Over.homMk (WidePullback.π (fun _ : Fin n => Z.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Z.hom) i) : schemePower Z n ⟶ Z)) =
        𝟙 (schemePower Z n) := by
    intro Z n
    apply Over.OverMorphism.ext
    apply WidePullback.hom_ext
    · intro i
      change WidePullback.lift (schemePower Z n).hom
          (fun j => ((Over.homMk (WidePullback.π (fun _ : Fin n => Z.hom) j)
            (WidePullback.π_arrow (fun _ : Fin n => Z.hom) j) : schemePower Z n ⟶ Z)).left)
          (fun j => Over.w ((Over.homMk (WidePullback.π (fun _ : Fin n => Z.hom) j)
            (WidePullback.π_arrow (fun _ : Fin n => Z.hom) j) : schemePower Z n ⟶ Z))) ≫
          WidePullback.π (fun _ : Fin n => Z.hom) i =
        (𝟙 (schemePower Z n).left) ≫ WidePullback.π (fun _ : Fin n => Z.hom) i
      rw [WidePullback.lift_π]
      exact (Category.id_comp (WidePullback.π (fun _ : Fin n => Z.hom) i)).symm
    · change WidePullback.lift (schemePower Z n).hom
        (fun j => ((Over.homMk (WidePullback.π (fun _ : Fin n => Z.hom) j)
          (WidePullback.π_arrow (fun _ : Fin n => Z.hom) j) : schemePower Z n ⟶ Z)).left)
        (fun j => Over.w ((Over.homMk (WidePullback.π (fun _ : Fin n => Z.hom) j)
          (WidePullback.π_arrow (fun _ : Fin n => Z.hom) j) : schemePower Z n ⟶ Z))) ≫
        WidePullback.base (fun _ : Fin n => Z.hom) =
        (𝟙 (schemePower Z n).left) ≫ WidePullback.base (fun _ : Fin n => Z.hom)
      rw [WidePullback.lift_base]
      exact (Category.id_comp (WidePullback.base (fun _ : Fin n => Z.hom))).symm
  have heInv : e.inv ≫ Y.structureMap = Y'.structureMap := by
    calc e.inv ≫ Y.structureMap = e.inv ≫ (e.hom ≫ Y'.structureMap) := by rw [he]
      _ = (e.inv ≫ e.hom) ≫ Y'.structureMap := by rw [Category.assoc]
      _ = Y'.structureMap := by rw [e.inv_hom_id]; exact Category.id_comp _
  let eOInv : Y'.over ⟶ Y.over := Over.homMk e.inv heInv
  let powInv : Yn' ⟶ Yn :=
    schemePowerLift Y.over n (fun i =>
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) i) : Yn' ⟶ Y'.over) ≫ eOInv)
  have eO_comp : eO ≫ eOInv = 𝟙 Y.over := by
    apply Over.OverMorphism.ext
    change e.hom ≫ e.inv = 𝟙 Y.scheme
    exact e.hom_inv_id
  have eOInv_comp : eOInv ≫ eO = 𝟙 Y'.over := by
    apply Over.OverMorphism.ext
    change e.inv ≫ e.hom = 𝟙 Y'.scheme
    exact e.inv_hom_id
  have hpow_proj : ∀ i : Fin n,
      pow ≫ (Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) i) : Yn' ⟶ Y'.over) =
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) : Yn ⟶ Y.over) ≫ eO := by
    intro i
    exact schemePowerLift_proj n (fun j =>
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) j)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) j) : Yn ⟶ Y.over) ≫ eO) i
  have hpowInv_proj : ∀ i : Fin n,
      powInv ≫ (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) : Yn ⟶ Y.over) =
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) i) : Yn' ⟶ Y'.over) ≫ eOInv := by
    intro i
    exact schemePowerLift_proj n (fun j =>
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) j)
        (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) j) : Yn' ⟶ Y'.over) ≫ eOInv) i
  have pow_powInv : pow ≫ powInv = 𝟙 Yn := by
    change pow ≫ schemePowerLift Y.over n (fun i =>
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) i) : Yn' ⟶ Y'.over) ≫ eOInv) = 𝟙 Yn
    rw [schemePowerLift_comp]
    have hfun : (fun i => pow ≫
        ((Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) i) : Yn' ⟶ Y'.over) ≫ eOInv)) =
        (fun i => (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) : Yn ⟶ Y.over)) := by
      funext i
      rw [← Category.assoc, hpow_proj i, Category.assoc, eO_comp, Category.comp_id]
    rw [hfun, schemePowerLift_id]
  have powInv_pow : powInv ≫ pow = 𝟙 Yn' := by
    change schemePowerLift Y.over n (fun i =>
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) i) : Yn' ⟶ Y'.over) ≫ eOInv) ≫ pow = 𝟙 Yn'
    rw [schemePowerLift_comp]
    have hfun : (fun i => powInv ≫
        ((Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) : Yn ⟶ Y.over) ≫ eO)) =
        (fun i => (Over.homMk (WidePullback.π (fun _ : Fin n => Y'.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y'.over.hom) i) : Yn' ⟶ Y'.over)) := by
      funext i
      rw [← Category.assoc, hpowInv_proj i, Category.assoc, eOInv_comp, Category.comp_id]
    rw [hfun, schemePowerLift_id]
  let powIso : Yn ≅ Yn' := ⟨pow, powInv, pow_powInv, powInv_pow⟩
  haveI hpowIso : IsIso pow.left := by
    change IsIso ((Over.forget (Spec (.of ℂ))).map pow)
    haveI : IsIso pow := Iso.isIso_hom powIso
    exact Functor.map_isIso (Over.forget (Spec (.of ℂ))) pow
  have hPowProper : IsProper pow.left :=
    (isProper_iff pow.left).2 ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨c, hcEquiv, hcEval, hcVirt⟩ :=
    stableMapVirtualClass_targetIso Y Y' e he n β
  obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ :=
    stableMapDMRealization_properties.{0} Y n β
  have hM : IsSeparatedDMFiniteType M := ⟨hMdm, hMsep, hMft⟩
  obtain ⟨_, _, hM'ft, hM'dm, hM'sep, hM'prop⟩ :=
    stableMapDMRealization_properties.{0} Y' n β'
  have hM' : IsSeparatedDMFiniteType M' := ⟨hM'dm, hM'sep, hM'ft⟩
  have hYnProps := schemePower_projective_integral Y n
  letI : IsIntegral Yn.left := hYnProps.1
  letI : IsLocallyNoetherian Yn.left := hYnProps.2.1
  letI : IsProjective Yn.hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
  letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
  letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
  have hYn'Props := schemePower_projective_integral Y' n
  letI : IsIntegral Yn'.left := hYn'Props.1
  letI : IsLocallyNoetherian Yn'.left := hYn'Props.2.1
  letI : IsProjective Yn'.hom := hYn'Props.2.2.1
  letI : LocallyOfFiniteType Yn'.hom := hYn'Props.2.2.2.1
  letI : IsSeparated Yn'.hom := hYn'Props.2.2.2.2.1
  letI : QuasiCompact Yn'.hom := hYn'Props.2.2.2.2.2
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : Yn'.left.Over (Spec (.of ℂ)) := ⟨Yn'.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
  letI : LocallyOfFiniteType (Yn'.left ↘ Spec (.of ℂ)) := hYn'Props.2.2.2.1
  let YnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  let Yn'Stack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn'.left, schemeStackMap Yn'.hom⟩
  have hYn : IsSeparatedDMFiniteType YnStack := schemeStackOver_dm_ft Yn
  have hYn' : IsSeparatedDMFiniteType Yn'Stack := schemeStackOver_dm_ft Yn'
  have hYnProper : dmFiniteTypeProperStacks.IsProperStack YnStack :=
    schemeStackOver_isProper Yn
  let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n β
  let ev' : StackOver.Hom M' Yn'Stack := evaluationProductMorphism Y' n β'
  have hEv : IsProperMorphismDMStacks hM hYn ev :=
    properDMStack_hom_isProper hM hYn hMprop ev
  have hEv' : IsProperMorphismDMStacks hM' hYn' ev' :=
    properDMStack_hom_isProper hM' hYn' hM'prop ev'
  have hc : IsProperMorphismDMStacks hM hM' c :=
    properDMStack_hom_isProper hM hM' hMprop c
  have hcomm_pow : (schemeStackMap pow.left).vcomp (schemeStackMap Yn'.hom) =
      schemeStackMap Yn.hom := by
    rw [← schemeStackMap_comp_eq, Over.w pow]
  let h_pow : StackOver.Hom YnStack Yn'Stack :=
    Over.homMk (schemeStackMap pow.left) hcomm_pow
  have hh_pow : IsProperMorphismDMStacks hYn hYn' h_pow :=
    properDMStack_hom_isProper hYn hYn' hYnProper h_pow
  have hProj_top : ∀ i : Fin n, powTop ≫ projY' i = projY i ≫ eTop' := by
    intro i
    have hp : pow ≫ pY' i = pY i ≫ eO := hpow_proj i
    have h1 : powTop ≫ projY' i = complexAnalytification.map (pow ≫ pY' i) :=
      (complexAnalytification.map_comp pow (pY' i)).symm
    have h2 : complexAnalytification.map (pow ≫ pY' i) =
        complexAnalytification.map (pY i ≫ eO) := congrArg complexAnalytification.map hp
    have h3 : complexAnalytification.map (pY i ≫ eO) = projY i ≫ eTop' :=
      complexAnalytification.map_comp (pY i) eO
    exact h1.trans (h2.trans h3)
  let γL : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun i => ordinaryCohomologyPullback ℂ eTop.hom (α i)
  have hCup_left :
      (externalCupProduct ℂ n projY) γL =
        (externalCupProduct ℂ n (fun i => projY i ≫ eTop')) α := by
    rw [externalCupProduct_eq_list_prod, externalCupProduct_eq_list_prod]
    apply congrArg List.prod
    rw [List.ofFn_inj]
    funext i
    dsimp only [γL]
    exact (ordinaryCohomologyPullback_comp_stage (projY i) eTop' (α i)).symm
  have hCup_pow := externalCupProduct_precomp ℂ powTop n projY' α
  have hfun : (fun i => powTop ≫ projY' i) = (fun i => projY i ≫ eTop') :=
    funext hProj_top
  have hCup_pow' :
      (externalCupProduct ℂ n (fun i => projY i ≫ eTop')) α =
        ordinaryCohomologyPullback ℂ powTop.hom (externalCupProduct ℂ n projY' α) := by
    exact (congrArg (fun f => (externalCupProduct ℂ n f) α) hfun).symm.trans hCup_pow
  have hCup :
      (externalCupProduct ℂ n projY) γL =
        ordinaryCohomologyPullback ℂ powTop.hom (externalCupProduct ℂ n projY' α) :=
    hCup_left.trans hCup_pow'
  haveI : IsProper pow.left := hPowProper
  have eval_push : ∀ (d : ℕ) (a : rationalChowGroup M.X (d : ℤ)),
      AlgebraicTopology.Singular.homologyMap ℚ (2 * d) powTop
        (evaluationCycleClass Y n β d a) =
      evaluationCycleClass Y' n β' d
        (chowProperPushforward ℂ (d : ℤ) hM hM' c hc a) := by
    intro d a
    have hPush_eq_obj : ∀ (U : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op U⟩),
        (((show M.toOver ⟶ Yn'Stack.toOver from c ≫ ev').left).app ⟨op U⟩).toFunctor.obj x =
        (((show M.toOver ⟶ Yn'Stack.toOver from ev ≫ h_pow).left).app ⟨op U⟩).toFunctor.obj x := by
      intro U x
      exact hcEval U x
    have hPush_eq :
        chowProperPushforward ℂ (d : ℤ) hM hYn'
          (show M.toOver ⟶ Yn'Stack.toOver from c ≫ ev')
          (dmStackProperComposition hM hM' hYn' c ev' hc hEv') =
        chowProperPushforward ℂ (d : ℤ) hM hYn'
          (show M.toOver ⟶ Yn'Stack.toOver from ev ≫ h_pow)
          (dmStackProperComposition hM hYn hYn' ev h_pow hEv hh_pow) :=
      chowProperPushforward_eq_of_obj_eq (d : ℤ) hM hYn'
        (show M.toOver ⟶ Yn'Stack.toOver from c ≫ ev')
        (show M.toOver ⟶ Yn'Stack.toOver from ev ≫ h_pow)
        (dmStackProperComposition hM hM' hYn' c ev' hc hEv')
        (dmStackProperComposition hM hYn hYn' ev h_pow hEv hh_pow)
        hPush_eq_obj
    have hchow :
        (chowProperPushforward ℂ (d : ℤ) hM' hYn' ev' hEv')
          (chowProperPushforward ℂ (d : ℤ) hM hM' c hc a) =
        (chowProperPushforward ℂ (d : ℤ) hYn hYn' h_pow hh_pow)
          (chowProperPushforward ℂ (d : ℤ) hM hYn ev hEv a) := by
      have h1 := congrArg (fun m => m a)
        (chowProperPushforward_comp ℂ (d : ℤ) hM hM' hYn' c ev' hc hEv').2
      have h2 := congrArg (fun m => m a)
        (chowProperPushforward_comp ℂ (d : ℤ) hM hYn hYn' ev h_pow hEv hh_pow).2
      exact h1.symm.trans ((DFunLike.congr_fun hPush_eq a).trans h2)
    let eY := (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (d : ℤ)).choose
    let eY' := (exists_addEquiv_chowGroup_schemeStack ℂ Yn'.left (d : ℤ)).choose
    have hagree := schemeStack_chowProperPushforward ℂ Yn Yn' pow (d : ℤ)
      hYn hYn' h_pow rfl hh_pow
      (chowProperPushforward ℂ (d : ℤ) hM hYn ev hEv a)
    have hagree' :
        LinearMap.lTensor ℚ eY'.toAddMonoidHom.toIntLinearMap
          (chowProperPushforward ℂ (d : ℤ) hM' hYn' ev' hEv'
            (chowProperPushforward ℂ (d : ℤ) hM hM' c hc a)) =
        LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.map ℂ pow.left).toIntLinearMap
          (LinearMap.lTensor ℚ eY.toAddMonoidHom.toIntLinearMap
            (chowProperPushforward ℂ (d : ℤ) hM hYn ev hEv a)) := by
      rw [hchow]
      exact hagree
    have hYeq : eY.toAddMonoidHom = chowGroupSchemeStackHom ℂ Yn.left (d : ℤ) :=
      chowGroupSchemeStackHom_eq_of_compat ℂ Yn.left (d : ℤ) _
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (d : ℤ)).choose_spec
    have hY'eq : eY'.toAddMonoidHom = chowGroupSchemeStackHom ℂ Yn'.left (d : ℤ) :=
      chowGroupSchemeStackHom_eq_of_compat ℂ Yn'.left (d : ℤ) _
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn'.left (d : ℤ)).choose_spec
    rw [hYeq, hY'eq] at hagree'
    have hdefY : evaluationCycleClass Y n β d a =
        projectiveCycleClass Yn (d : ℤ)
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn.left (d : ℤ)).toIntLinearMap
            (chowProperPushforward ℂ (d : ℤ) hM hYn ev hEv a)) := rfl
    have hdefY' : evaluationCycleClass Y' n β' d
        (chowProperPushforward ℂ (d : ℤ) hM hM' c hc a) =
        projectiveCycleClass Yn' (d : ℤ)
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn'.left (d : ℤ)).toIntLinearMap
            (chowProperPushforward ℂ (d : ℤ) hM' hYn' ev' hEv'
              (chowProperPushforward ℂ (d : ℤ) hM hM' c hc a))) := rfl
    rw [hdefY, hdefY']
    refine (projectiveCycleClass_proper_pushforward Yn Yn' pow d
      (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn.left (d : ℤ)).toIntLinearMap
        (chowProperPushforward ℂ (d : ℤ) hM hYn ev hEv a))).symm.trans ?_
    exact congrArg (projectiveCycleClass Yn' (d : ℤ)) hagree'.symm
  have evalZeroY : ∀ d : ℕ, evaluationCycleClass Y n β d 0 = 0 := by
    intro d
    change (projectiveCycleClass Yn (d : ℤ))
      (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn.left (d : ℤ)).toIntLinearMap
        (chowProperPushforward ℂ (d : ℤ) hM hYn ev hEv 0)) = 0
    simp only [map_zero]
  have evalZeroY' : ∀ d : ℕ, evaluationCycleClass Y' n β' d 0 = 0 := by
    intro d
    change (projectiveCycleClass Yn' (d : ℤ))
      (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn'.left (d : ℤ)).toIntLinearMap
        (chowProperPushforward ℂ (d : ℤ) hM' hYn' ev' hEv' 0)) = 0
    simp only [map_zero]
  have hEvalVirt : ∀ d : ℕ,
      evaluationCycleClass Y' n β' d (virtualFundamentalClass Y' n β' (d : ℤ)) =
      AlgebraicTopology.Singular.homologyMap ℚ (2 * d) powTop
        (evaluationCycleClass Y n β d (virtualFundamentalClass Y n β (d : ℤ))) := by
    intro d
    have hV := hcVirt hM hM' hc (d : ℤ)
    rw [← hV]
    exact (eval_push d (virtualFundamentalClass Y n β (d : ℤ))).symm
  let leftPair (d : ℕ) : ℂ :=
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Yn)) (2 * d)
      ((externalCupProduct ℂ n projY γL) (2 * d))
      (evaluationCycleClass Y n β d (virtualFundamentalClass Y n β (d : ℤ)))
  let rightPair (d : ℕ) : ℂ :=
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Yn')) (2 * d)
      ((externalCupProduct ℂ n projY' α) (2 * d))
      (evaluationCycleClass Y' n β' d (virtualFundamentalClass Y' n β' (d : ℤ)))
  have hPairEq : ∀ d : ℕ, leftPair d = rightPair d := by
    intro d
    dsimp only [leftPair, rightPair]
    rw [hEvalVirt d]
    rw [← mixedKroneckerPairing_naturality ℂ powTop (2 * d)
      ((externalCupProduct ℂ n projY' α) (2 * d))
      (evaluationCycleClass Y n β d (virtualFundamentalClass Y n β (d : ℤ)))]
    congr 1
    rw [← ordinaryCohomologyPullback_apply ℂ powTop
      (externalCupProduct ℂ n projY' α) (2 * d)]
    rw [hCup]
  have vfZeroY : ∀ k : ℤ, k ≠ gwVirtualDimension Y n β →
      (virtualFundamentalClass Y n β).classes k = 0 := by
    intro k hk
    have h := virtualFundamentalClass_expectedSupport Y n β k ?_
    · simpa using h
    · change k ≠ gwVirtualDimension Y n β
      exact hk
  have vfZeroY' : ∀ k : ℤ, k ≠ gwVirtualDimension Y' n β' →
      (virtualFundamentalClass Y' n β').classes k = 0 := by
    intro k hk
    have h := virtualFundamentalClass_expectedSupport Y' n β' k ?_
    · simpa using h
    · change k ≠ gwVirtualDimension Y' n β'
      exact hk
  by_cases hDneg : gwVirtualDimension Y n β < 0
  · rw [primaryCorrelator_eq_zero_of_neg Y n β hDneg γL]
    by_cases hD'neg : gwVirtualDimension Y' n β' < 0
    · rw [primaryCorrelator_eq_zero_of_neg Y' n β' hD'neg α]
    · have hD'nn : 0 ≤ gwVirtualDimension Y' n β' := le_of_not_gt hD'neg
      let d' := (gwVirtualDimension Y' n β').toNat
      have hD'eq : gwVirtualDimension Y' n β' = (d' : ℤ) :=
        (Int.toNat_of_nonneg hD'nn).symm
      rw [primaryCorrelator_eq_pairing Y' n β' d' hD'eq α]
      change (0 : ℂ) = rightPair d'
      have hleftzero : leftPair d' = 0 := by
        dsimp only [leftPair]
        have hzero : (virtualFundamentalClass Y n β).classes (d' : ℤ) = 0 := by
          apply vfZeroY
          have : (0 : ℤ) ≤ (d' : ℤ) := Int.natCast_nonneg d'
          omega
        rw [hzero, evalZeroY d']
        simp
      have hrightzero : rightPair d' = 0 := by
        rw [← hPairEq d']
        exact hleftzero
      rw [hrightzero]
  · have hDnn : 0 ≤ gwVirtualDimension Y n β := le_of_not_gt hDneg
    let d := (gwVirtualDimension Y n β).toNat
    have hDeq : gwVirtualDimension Y n β = (d : ℤ) :=
      (Int.toNat_of_nonneg hDnn).symm
    rw [primaryCorrelator_eq_pairing Y n β d hDeq γL]
    change leftPair d = primaryCorrelator Y' n β' α
    by_cases hD'neg : gwVirtualDimension Y' n β' < 0
    · rw [primaryCorrelator_eq_zero_of_neg Y' n β' hD'neg α]
      have hrightzero : rightPair d = 0 := by
        dsimp only [rightPair]
        have hzero : (virtualFundamentalClass Y' n β').classes (d : ℤ) = 0 := by
          apply vfZeroY'
          have : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
          omega
        rw [hzero, evalZeroY' d]
        simp
      rw [hPairEq d, hrightzero]
    · have hD'nn : 0 ≤ gwVirtualDimension Y' n β' := le_of_not_gt hD'neg
      let d' := (gwVirtualDimension Y' n β').toNat
      have hD'eq : gwVirtualDimension Y' n β' = (d' : ℤ) :=
        (Int.toNat_of_nonneg hD'nn).symm
      rw [primaryCorrelator_eq_pairing Y' n β' d' hD'eq α]
      change leftPair d = rightPair d'
      by_cases hdd : d = d'
      · rw [← hdd]
        exact hPairEq d
      · have hleftzero : leftPair d = 0 := by
          have hrightzero : rightPair d = 0 := by
            dsimp only [rightPair]
            have hzero : (virtualFundamentalClass Y' n β').classes (d : ℤ) = 0 := by
              apply vfZeroY'
              intro h
              apply hdd
              have hcast : (d : ℤ) = (d' : ℤ) := h.trans hD'eq
              omega
            rw [hzero, evalZeroY' d]
            simp
          rw [hPairEq d, hrightzero]
        have hrightzero : rightPair d' = 0 := by
          have hleftzero' : leftPair d' = 0 := by
            dsimp only [leftPair]
            have hzero : (virtualFundamentalClass Y n β).classes (d' : ℤ) = 0 := by
              apply vfZeroY
              intro h
              apply hdd
              have hcast : (d' : ℤ) = (d : ℤ) := h.trans hDeq
              omega
            rw [hzero, evalZeroY d']
            simp
          rw [← hPairEq d']
          exact hleftzero'
        exact hleftzero.trans hrightzero.symm

end HodgeAtoms
