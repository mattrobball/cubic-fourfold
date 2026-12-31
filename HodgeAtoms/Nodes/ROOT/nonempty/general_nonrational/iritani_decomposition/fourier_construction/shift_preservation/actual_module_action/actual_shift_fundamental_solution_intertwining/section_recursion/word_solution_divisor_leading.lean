module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character_effective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.divisor_multiplier_expansion
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.lambda_cancel
import HodgeAtoms.Nodes.«def».iritani.master_borel_fixed_detection
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


theorem borelWordSolution_divisor_leading :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (e : D[X, I]),
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[e] = 0 →
      let h : H := DirectSum.of (fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] k : Type)) 2 ξ
      ∀ b : H, B.symm (cor e 0 [b, h]) = if e = 0 then h * b else 0 := by
  intro H B cor hin ξ e hchar h b
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) H := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  letI : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    complexPoint_continuousSMul _
  have hχ : equivariantDegreeTwoCharacter W[X, I] ξ e = 0 :=
    (masterCurveDegreeTwoCharacter_effective X I r hr hcodim g ξ e).symm.trans hchar
  have hdiv := borelWordSolution_divisor W[X, I] action B cor hin ξ e b
  rw [hχ] at hdiv
  simp only [MvPolynomial.C_0, zero_mul, map_zero, zero_add] at hdiv
  have helem : algebraMap P L[X, I] (MvPolynomial.X false) *
        borelWordSolution W[X, I] B cor e [h] b =
      ((1 : A) ⊗ₜ[P] (Polynomial.C
        (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] k : Type)) 2 ξ) :
          BorelLoopCohomologyRing F[X, I] ℂ)) *
        borelWordSolution W[X, I] B cor e [] b := hdiv
  have hexph := borelWordSolution_expansion W[X, I] action B cor hin e [h] b
  have hexp0 := borelWordSolution_expansion W[X, I] action B cor hin e [] b
  have hz := borelLoopExpansionAtInfinity_z_mul F[X, I] ℂ hexph
  have hmul := borelLoopExpansionAtInfinity_divisor_multiplier F[X, I] (0 : ℂ) ξ hexp0
  simp only [zero_smul, zero_add] at hmul
  have hc1 : borelWordCoefficient W[X, I] B cor e [h] b (-1) =
      B.symm (cor e 0 [b, h]) := by
    rw [borelWordCoefficient_apply, if_neg (by norm_num),
      if_pos (show ((-1 : ℤ) < 0 ∧ ¬ (e = 0 ∧ [h] = ([] : List H))) from
        ⟨by norm_num, by simp⟩)]
    norm_num
  have hc0 : borelWordCoefficient W[X, I] B cor e [] b 0 =
      if e = 0 then b else 0 := by
    rw [borelWordCoefficient_apply, if_pos rfl]
    by_cases he : e = 0 <;> simp [he]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul _
  have hX : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hZ : ∀ (t : ℂˣ) (z : ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g Limits.coprod.inr (iF := g.centerComponent) (by simp)
  have hXt : ∀ (t : ℂˣ) (xt : ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))),
      Point.continuousMap g.special (t • xt) =
        t • Point.continuousMap g.special xt :=
    masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
      (iF := g.special) (by simp)
  have key : ∀ {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (htriv : ∀ (t : ℂˣ) (y : F), t • y = y) (f : C(F, F[X, I]))
      (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x),
      borelCohomologyRingPullback (R := ℂ) f hf (B.symm (cor e 0 [b, h])) =
        borelCohomologyRingPullback (R := ℂ) f hf (if e = 0 then h * b else 0) := by
    intro F _ _ _ htriv f hf
    have hzF := borelLoopExpansionAtInfinity_pullback F htriv f hf _ _ hz
    have hmulF := borelLoopExpansionAtInfinity_pullback F htriv f hf _ _ hmul
    rw [helem] at hzF
    have hdiff := borelLoopExpansionAtInfinity_add _ _
      hzF (borelLoopExpansionAtInfinity_smul _ _ (-1 : ℂ) hmulF)
    have hdiff0 : BorelLoopExpansionAtInfinity F ℂ 0
        (fun i => borelCohomologyRingPullback (R := ℂ) f hf
            (borelWordCoefficient W[X, I] B cor e [h] b (i - 1)) +
          (-1 : ℂ) • borelCohomologyRingPullback (R := ℂ) f hf
            (DirectSum.of (fun k : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] k : Type)) 2 ξ *
              borelWordCoefficient W[X, I] B cor e [] b i)) := by
      convert hdiff using 1
      module
    have h0 := borelLoopExpansionAtInfinity_zero_coeff F htriv _ hdiff0 0
    simp only [zero_sub, neg_one_smul, ← sub_eq_add_neg] at h0
    rw [hc1, hc0] at h0
    by_cases he : e = 0
    · rw [if_pos he] at h0
      rw [if_pos he]
      exact sub_eq_zero.mp h0
    · rw [if_neg he] at h0
      rw [if_neg he, map_zero]
      simp only [mul_zero, map_zero, sub_zero] at h0
      exact h0
  apply masterBorelFixedDetection X.over I r hr hcodim g
  calc masterBorelRestriction (R := ℂ) X.over I g (B.symm (cor e 0 [b, h]))
      = (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX
          (B.symm (cor e 0 [b, h])),
        borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ
          (B.symm (cor e 0 [b, h])),
        borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt
          (B.symm (cor e 0 [b, h]))) :=
        masterBorelRestriction_apply X.over I g _
    _ = (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX
          (if e = 0 then h * b else 0),
        borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ
          (if e = 0 then h * b else 0),
        borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt
          (if e = 0 then h * b else 0)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact key (fun t y => rfl) (Point.continuousMap g.infinityComponent) hX
        · exact key (fun t y => rfl) (Point.continuousMap g.centerComponent) hZ
        · exact key (fun t y => rfl) (Point.continuousMap g.special) hXt
    _ = masterBorelRestriction (R := ℂ) X.over I g (if e = 0 then h * b else 0) :=
        (masterBorelRestriction_apply X.over I g _).symm

end HodgeAtoms
