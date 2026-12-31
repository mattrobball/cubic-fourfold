module
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_stage_component
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_wdvv_iterated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_wdvv_descent
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.def.iritani.master_borel_blowup_coordinates.borel_pullback_id
import Mathlib.Algebra.Group.Action.TransferInstance
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_surjective
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_exists
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_class
import HodgeAtoms.Nodes.def.iritani.ordinary_vanish_above_dimension
import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject
import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)


/-- Transport regularity of the Borel parameter across an equivariant homeomorphism. -/
theorem borelLambda_injective_equivariant {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (e : A ≃ₜ B) (he : ∀ (t : ℂˣ) x, e (t • x) = t • e x)
    (h : Function.Injective (fun w : BorelCohomologyRing A ℂ => borelLambda A ℂ * w)) :
    Function.Injective (fun w : BorelCohomologyRing B ℂ => borelLambda B ℂ * w) := by
  have hinv : ∀ (t : ℂˣ) x, e.symm (t • x) = t • e.symm x := by
    intro t x
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have left : Function.LeftInverse (borelCohomologyRingPullback (R := ℂ) e.symm.toContinuousMap hinv)
      (borelCohomologyRingPullback (R := ℂ) e.toContinuousMap he) := by
    intro x
    have eq : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id B :=
      ContinuousMap.ext fun x => e.apply_symm_apply x
    have heq : ∀ (t : ℂˣ) x, (e.toContinuousMap.comp e.symm.toContinuousMap) (t • x) =
        t • (e.toContinuousMap.comp e.symm.toContinuousMap) x := by rw [eq]; exact fun _ _ => rfl
    exact (borelCohomologyRingPullback_comp _ he _ hinv heq x).symm.trans
      (borelCohomologyRingPullback_eq_id_apply _ heq (fun _ _ => rfl) eq x)
  intro x y hxy
  apply left.injective
  apply h
  change borelLambda B ℂ * x = borelLambda B ℂ * y at hxy
  have hh := congrArg (borelCohomologyRingPullback (R := ℂ) e.toContinuousMap he) hxy
  rw [map_mul, map_mul, borelCohomologyRingPullback_lambda (R := ℂ) e.toContinuousMap he] at hh
  exact hh

/-- Multiplication by the equivariant parameter for the residual second-circle
action on a finite Borel model is injective, via the Lefschetz class of the mixed
stage variety. -/
theorem borelLambda_injective_torusBorelResidual (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (k : ℕ) :
    letI := loopCocharacterAction 1 0 (ComplexPoint V.over)
    letI := torusBorelResidualMulAction (Y := ComplexPoint V.over) k
    letI := torusBorelResidual_continuousSMul (Y := ComplexPoint V.over) k
    Function.Injective
      (fun w : BorelCohomologyRing ↥(borelApproximation (ComplexPoint V.over) k) ℂ =>
        borelLambda _ ℂ * w) := by
  let first := Mod.scalarRestriction (loopTorusCocharacter 1 0).hom.hom V.over
  let second := Mod.scalarRestriction (loopTorusCocharacter 0 1).hom.hom V.over
  letI := loopCocharacterAction 1 0 (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul 1 0 (ComplexPoint V.over)
  letI := torusBorelResidualMulAction (Y := ComplexPoint V.over) k
  letI := torusBorelResidual_continuousSMul (Y := ComplexPoint V.over) k
  obtain ⟨B,U,uact,π,Y,c,coord,eB,e,hchart,hass,htor,hint,hproj,hsm⟩ :=
    exists_torusBorelStageVariety V action k
  have commute : ∀ {Z : Over S} (g t : Z ⟶ (T).X) (x : Z ⟶ V.over),
      lift t (lift g x ≫ first.smul) ≫ second.smul =
        lift g (lift t x ≫ second.smul) ≫ first.smul := by
    intro Z g t x
    let a := (loopTorusCocharacter 1 0).hom.hom
    let b := (loopTorusCocharacter 0 1).hom.hom
    change lift t (lift g x ≫ (a ▷ V.over) ≫ γ[(T₂).X, V.over]) ≫
        (b ▷ V.over) ≫ γ[(T₂).X, V.over] =
      lift g (lift t x ≫ (b ▷ V.over) ≫ γ[(T₂).X, V.over]) ≫
        (a ▷ V.over) ≫ γ[(T₂).X, V.over]
    simp only [← Category.assoc, lift_whiskerRight]
    change (t ≫ b) • ((g ≫ a) • x) = (g ≫ a) • ((t ≫ b) • x)
    rw [← mul_smul, ← mul_smul, mul_comm]
  letI : ModObj (T).X V.over := second
  obtain ⟨m,hm⟩ := residualCoverAction (H := (T).X) hass commute
  let A := (Over.map B.hom).obj Y
  have hsmA : Smooth A.hom := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim V.over.left + k) A.hom
  let W : SmoothProjectiveComplexVariety := { scheme := A.left, structureMap := A.hom }
  letI : ModObj (T).X W.over := m
  letI : MulAction ℂˣ (ComplexPoint W.over) := e.toEquiv.mulAction ℂˣ
  have he : ∀ (t : ℂˣ) (x : ComplexPoint W.over), e (t • x) = t • e x :=
    fun t x => e.apply_symm_apply _
  letI : ContinuousSMul ℂˣ (ComplexPoint W.over) :=
    ⟨e.symm.continuous.comp (continuous_fst.smul (e.continuous.comp continuous_snd))⟩
  have hact : IsRankOneTorusAction W := by
    intro t y
    apply e.injective
    rw [he]
    have repr : ∃ (u : ComplexPoint U) (x : ComplexPoint V.over), Point.map c (lift u x) = y := by
      obtain ⟨⟨v,x⟩,hx⟩ := Quotient.exists_rep (e y)
      refine ⟨coord.symm v,x,e.injective ?_⟩
      rw [(((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart).2 _).2 x,
        coord.apply_symm_apply]
      exact hx
    obtain ⟨u,x,rfl⟩ := repr
    let t' := TauCeti.SplitTorus.schemePointsMulEquiv (ClosedPointAction.baseIso.hom ≫ t) ⟨0⟩
    let x' : ComplexPoint V.over := lift t x ≫ second.smul
    have hv : x' = (loopCocharacter 0 1 t') • x :=
      (isRankOneTorusAction_loopCocharacter V action 0 1 t x).symm
    have hx := (((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart).2 u).2
    change t' • e (Point.map c (lift u x)) = e (lift t (lift u x ≫ c) ≫ m.smul)
    rw [hm t u x]
    change t' • e (Point.map c (lift u x)) = e (Point.map c (lift u x'))
    rw [hx, hx, hv]
    exact torusBorelResidual_smul_mk k t' (coord u) x
  have hiW : IsIntegral W.over.left := W.isIntegral
  have hsW : Smooth W.over.hom := W.smooth
  let n := TopologicalSpace.dim W.over.left
  have hdim : SmoothOfRelativeDimension n W.over.hom := SmoothOfRelativeDimension.of_isIntegral W.over.hom
  obtain ⟨a,ha⟩ := exists_borel_lefschetz_class W hact n
  exact borelLambda_injective_equivariant (A := ComplexPoint W.over) e he
    (borelLambda_injective_of_lefschetz_class (ComplexPoint W.over) a n
      (ordinaryCohomologyRing_vanish_above_dimension W n) ha)

/-- The constant fibre inclusion into the rank-two model is the iterated fibre
inclusion followed by the inverse iterated identification. -/
theorem torusBorelFibreInclusion_comp_iteratedInv (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)] (k : ℕ) :
    letI := loopCocharacterAction 1 0 (ComplexPoint V.over)
    letI := torusBorelResidualMulAction (Y := ComplexPoint V.over) k
    (TopCat.ofHom ⟨fun z => TauCeti.BalancedProduct.mk (Bool → ℂˣ)
          (fun _ => (⟨Pi.single 0 1, by
            change Pi.single (0 : Fin (k + 1)) 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ :
            Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))) z,
          continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩ :
        TopCat.of (ComplexPoint V.over) ⟶
          torusBorelApproximation Bool (ComplexPoint V.over) k) ≫
      TopCat.ofHom (torusBorelIteratedHomeomorph (Y := ComplexPoint V.over) k).symm.toContinuousMap =
    borelFibreInclusion (ComplexPoint V.over) k ≫
      borelFibreInclusion ↥(borelApproximation (ComplexPoint V.over) k) k := by
  letI := loopCocharacterAction 1 0 (ComplexPoint V.over)
  letI := torusBorelResidualMulAction (Y := ComplexPoint V.over) k
  apply ConcreteCategory.hom_ext
  intro z
  exact (torusBorelIteratedHomeomorph (Y := ComplexPoint V.over) k).symm_apply_eq.mpr
    (torusBorelIteratedHomeomorph_fibre k z).symm

/-- Fibre surjectivity at the finite stage for the rank-two Borel model: every
degree `d` class of `V(ℂ)` is the restriction of a degree `d` class of
`torusBorelApproximation Bool V(ℂ) k`. -/
theorem torusBorelApproximation_fibre_surjective (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) :
    ∀ (k d : ℕ) (y : (TopCat.of (ComplexPoint V.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      ∃ w : (torusBorelApproximation Bool (ComplexPoint V.over) k).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d,
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨fun z => TauCeti.BalancedProduct.mk (Bool → ℂˣ)
          (fun _ => ⟨Pi.single 0 1, by
            change Pi.single (0 : Fin (k + 1)) 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩) z,
          continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩) d).hom w = y := by
  intro k d y
  letI := loopCocharacterAction 1 0 (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul 1 0 (ComplexPoint V.over)
  letI := torusBorelResidualMulAction (Y := ComplexPoint V.over) k
  letI := torusBorelResidual_continuousSMul (Y := ComplexPoint V.over) k
  have hinj_a := borelLambda_injective_loopCocharacter V action 1 0
  have hinj_b := borelLambda_injective_torusBorelResidual V action k
  obtain ⟨y₁, hy₁⟩ := borelStageRes_surjective_of_lambda_injective
    (ComplexPoint V.over) hinj_a d y
  let y₂ := borelStageComponent (ComplexPoint V.over) k d y₁
  have hy₂ : borelStageRes (ComplexPoint V.over) k d y₂ = y :=
    (borelStageRes_stageComponent _ k d y₁).trans hy₁
  obtain ⟨w₁, hw₁⟩ := borelStageRes_surjective_of_lambda_injective
    ↥(borelApproximation (ComplexPoint V.over) k) hinj_b d y₂
  have hw₂ := (borelStageRes_stageComponent ↥(borelApproximation (ComplexPoint V.over) k) k d w₁).trans hw₁
  rw [borelStageRes_apply] at hy₂ hw₂
  refine ⟨(TopCat.singularCohomologyMap
    (TopCat.ofHom (torusBorelIteratedHomeomorph (Y := ComplexPoint V.over) k).symm.toContinuousMap)
    d).hom (borelStageComponent _ k d w₁), ?_⟩
  have hmorph := torusBorelFibreInclusion_comp_iteratedInv V k
  erw [← TopCat.singularCohomologyMap_comp_apply, hmorph,
    TopCat.singularCohomologyMap_comp_apply, hw₂, hy₂]

end HodgeAtoms
