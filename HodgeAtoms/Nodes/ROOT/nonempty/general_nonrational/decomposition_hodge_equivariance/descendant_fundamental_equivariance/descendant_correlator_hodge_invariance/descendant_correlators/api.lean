module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.numerical_correlator_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A rational descendant correlator of homogeneous classes vanishes unless the total
cohomological degree is twice the virtual dimension after the psi powers are removed. -/
@[blueprint "HodgeAtoms.descendantCorrelators_eq_zero_of_homogeneous_degree"]
theorem descendantCorrelators_eq_zero_of_homogeneous_degree
    (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    [SmoothOfRelativeDimension N Y.structureMap] (n : ℕ) (b : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (e : Fin n → ℕ)
    (a : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) (e i)))
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of Complex))]
    (hdeg : ((∑ i, e i : ℕ) : Int) ≠
      2 * ((N : Int) + numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left) N d +
        (n : Int) - 3 - ∑ i, (b i : Int))) :
    (descendantCorrelators Y n b).2 d (fun i => DirectSum.of _ (e i) (a i)) = 0 := by
  classical
  -- Match on a fresh integer. The branch proof keeps the ofNat equation for its cast
  -- and never rewrites the discriminant of the correlator's own match.
  have hmatch {A : Type} (z : ℤ) (x : A)
      (F : ∀ k : ℕ, z = Int.ofNat k → A → ℚ)
      (hF : ∀ k (h : z = Int.ofNat k), F k h x = 0) :
      (match h : z with
        | Int.negSucc _ => fun _ => (0 : ℚ)
        | Int.ofNat k => F k h) x = 0 := by
    match z with
    | Int.negSucc _ => rfl
    | Int.ofNat k => exact hF k rfl
  unfold descendantCorrelators
  refine Finset.sum_eq_zero ?_
  intro β hβ
  have hrep : β ∈ representedStableMapHomologyClasses Y.over d := by
    simpa only [Set.Finite.mem_toFinset] using hβ
  beta_reduce
  extract_lets hd D cycleDimension Yn hYnProps TY TYn projTop extProd
  let x : Fin n → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r) :=
    fun i => DirectSum.of _ (e i) (a i)
  apply hmatch cycleDimension x
  intro k hk
  have hD : D =
      (N : Int) + (tangentFirstChernClass Y.over N).2.2 β + (n : Int) - 3 := by
    dsimp only [D]
    have : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    have hN : hd.choose = N := by
      have hdim := SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := Y.structureMap) (d := hd.choose)
      have hdimN := SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := Y.structureMap) (d := N)
      exact_mod_cast hdim.symm.trans hdimN
    have hChern (d1 d2 : ℕ) [SmoothOfRelativeDimension d1 Y.over.hom]
        [SmoothOfRelativeDimension d2 Y.over.hom] (h : d1 = d2) :
        (tangentFirstChernClass Y.over d1).2.2 β =
          (tangentFirstChernClass Y.over d2).2.2 β := by
      subst h
      rfl
    rw [hChern hd.choose N hN, hN]
  have hkInt : (k : Int) =
      Stack.gwVirtualDimension Y n β - ∑ i, (b i : Int) := by
    have hkEq : (k : Int) = cycleDimension := hk.symm
    rw [hkEq]
    simp only [cycleDimension]
    rw [hD, Stack.gwVirtualDimension_eq Y N n β]
  have hformula : (k : Int) =
      (N : Int) + numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left) N d +
        (n : Int) - 3 - ∑ i, (b i : Int) := by
    rw [hkInt, Stack.gwVirtualDimension_eq Y N n β,
      tangentFirstChern_eq_numerical_of_represented Y N d β hrep]
  have hne : 2 * k ≠ ∑ i, e i := by
    intro hsum
    apply hdeg
    rw [← hsum]
    have hcast : ((2 * k : ℕ) : Int) = 2 * (k : Int) := by
      rw [Nat.cast_mul]
      rfl
    rw [hcast, hformula]
  have hcomp :=
    externalCupProduct_component_eq_zero Rat n projTop e a (2 * k) hne
  rw [hcomp, map_zero, LinearMap.zero_apply]

/-- At exponent zero, the fixed-class rational descendant correlator vanishes when the
virtual dimension is negative, and in virtual dimension `d` it is the rational Kronecker
pairing of the degree `2d` external cup product with the evaluation cycle class of the
virtual class. -/
@[blueprint "HodgeAtoms.descendantCorrelators_zero_apply_cases"]
theorem descendantCorrelators_zero_apply_cases
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (Stack.gwVirtualDimension Y n β < 0 →
      (descendantCorrelators Y n (fun _ => 0)).1 β α = 0) ∧
    (∀ d : ℕ, Stack.gwVirtualDimension Y n β = (d : ℤ) →
      (descendantCorrelators Y n (fun _ => 0)).1 β α = mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
        (DirectSum.component ℚ ℕ
          (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * d)
          (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α))
        (Stack.evaluationCycleClass Y n β d (Stack.virtualFundamentalClass Y n β (d : ℤ)))) := by
  constructor
  · intro hneg
    classical
    unfold descendantCorrelators
    dsimp only
    letI : SmoothOfRelativeDimension
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
    have hcycle : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
          (tangentFirstChernClass Y.over
            (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
          (n : ℤ) - 3 - ∑ i : Fin n, ((0 : ℕ) : ℤ) =
        Stack.gwVirtualDimension Y n β := by
      dsimp only [Stack.gwVirtualDimension]
      simp
    have hmatch : ∀ {A : Type} (z : ℤ) (x : A) (F : ∀ k : ℕ, z = (k : ℤ) → A → ℚ),
        (∀ (k : ℕ) (h : z = (k : ℤ)), F k h x = 0) →
        (match h : z with
          | Int.negSucc _ => fun _ => (0 : ℚ)
          | Int.ofNat k => F k h) x = 0 := by
      intro A z x F hF
      match z with
      | Int.negSucc _ => rfl
      | Int.ofNat k => exact hF k rfl
    refine hmatch _ α _ ?_
    intro k hk
    exfalso
    have h1 : Stack.gwVirtualDimension Y n β = (k : ℤ) := hcycle.symm.trans hk
    rw [h1] at hneg
    have h2 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    omega
  · intro d hd
    classical
    unfold descendantCorrelators
    dsimp only
    letI : SmoothOfRelativeDimension
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
    have hcycle : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
          (tangentFirstChernClass Y.over
            (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
          (n : ℤ) - 3 - ∑ i : Fin n, ((0 : ℕ) : ℤ) =
        Stack.gwVirtualDimension Y n β := by
      dsimp only [Stack.gwVirtualDimension]
      simp
    have hmatch : ∀ {A : Type} (z : ℤ) (x : A) (F : ∀ k : ℕ, z = (k : ℤ) → A → ℚ) (t : ℚ),
        (∀ (k : ℕ) (h : z = (k : ℤ)), F k h x = t) → 0 ≤ z →
        (match h : z with
          | Int.negSucc _ => fun _ => (0 : ℚ)
          | Int.ofNat k => F k h) x = t := by
      intro A z x F t hF hz
      match z with
      | Int.negSucc m =>
        exfalso
        have h0 := Int.negSucc_lt_zero m
        omega
      | Int.ofNat k => exact hF k rfl
    have hYnProps := schemePower_projective_integral Y n
    letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hYnProps.1
    letI : IsLocallyNoetherian (schemePower Y.over n).left := hYnProps.2.1
    letI : IsProjective (schemePower Y.over n).hom :=
      hYnProps.2.2.1
    letI : LocallyOfFiniteType (schemePower Y.over n).hom := hYnProps.2.2.2.1
    letI : IsSeparated (schemePower Y.over n).hom := hYnProps.2.2.2.2.1
    letI : QuasiCompact (schemePower Y.over n).hom := hYnProps.2.2.2.2.2
    letI : (schemePower Y.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower Y.over n).hom⟩
    letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      hYnProps.2.2.2.1
    obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ :=
      Stack.stableMapDMRealization_properties.{0} Y n β
    have hM : IsDeligneMumford (Stack.stableMapDMRealization Y n β).X ∧
        Stack.dmFiniteTypeProperStacks.IsSeparatedStack (Stack.stableMapDMRealization Y n β) ∧
        Stack.dmFiniteTypeProperStacks.IsFiniteTypeStack (Stack.stableMapDMRealization Y n β) :=
      ⟨hMdm, hMsep, hMft⟩
    have hYn := Stack.schemeStackOver_dm_ft (schemePower Y.over n)
    have hEvProper := Stack.properDMStack_hom_isProper hM hYn hMprop
      (evaluationProductMorphism Y n β)
    have hcast : ∀ (z : ℤ) (m : ℕ) (hz : z = (m : ℤ))
        (t : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup
          (schemePower Y.over n).left z)),
        cast (congrArg (fun w : ℤ => ↥(show ModuleCat ℚ from match w with
            | .ofNat mm => AlgebraicTopology.Singular.Homology ℚ
                (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * mm)
            | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) hz)
          (projectiveCycleClass (schemePower Y.over n) z t) =
        projectiveCycleClass (schemePower Y.over n) (m : ℤ)
          (cast (congrArg (fun w : ℤ => TensorProduct ℤ ℚ
            (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left w)) hz) t) := by
      intro z m hz t
      subst hz
      rfl
    have hteleq : ∀ (z : ℤ) (m : ℕ) (hz : z = (m : ℤ)),
        cast (congrArg (fun w : ℤ => TensorProduct ℤ ℚ
            (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left w)) hz)
          (LinearMap.lTensor ℚ (Stack.chowGroupSchemeStackHom ℂ (schemePower Y.over n).left
              z).toIntLinearMap
            (Stack.chowProperPushforward ℂ z hM hYn (evaluationProductMorphism Y n β) hEvProper
              (Stack.virtualFundamentalClass Y n β z))) =
        LinearMap.lTensor ℚ (Stack.chowGroupSchemeStackHom ℂ (schemePower Y.over n).left
            (m : ℤ)).toIntLinearMap
          (Stack.chowProperPushforward ℂ (m : ℤ) hM hYn (evaluationProductMorphism Y n β) hEvProper
            (Stack.virtualFundamentalClass Y n β (m : ℤ))) := by
      intro z m hz
      subst hz
      rfl
    refine hmatch _ α _ _ ?_ ?_
    · intro k hk
      have hkd : k = d := by
        have h1 : (k : ℤ) = (d : ℤ) := hk.symm.trans (hcycle.trans hd)
        exact_mod_cast h1
      subst hkd
      have hdesc0 : descendantEvaluationCycle Y n β (fun _ => 0) =
          LinearMap.lTensor ℚ (Stack.chowGroupSchemeStackHom ℂ (schemePower Y.over n).left
              (((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
                (tangentFirstChernClass Y.over
                  (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
                (n : ℤ) - 3 - ∑ i : Fin n, ((0 : ℕ) : ℤ))).toIntLinearMap
            (Stack.chowProperPushforward ℂ
              (((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
                (tangentFirstChernClass Y.over
                  (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
                (n : ℤ) - 3 - ∑ i : Fin n, ((0 : ℕ) : ℤ)) hM hYn
              (evaluationProductMorphism Y n β) hEvProper
              (Stack.virtualFundamentalClass Y n β
                (((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
                  (tangentFirstChernClass Y.over
                    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
                  (n : ℤ) - 3 - ∑ i : Fin n, ((0 : ℕ) : ℤ)))) := by
        unfold descendantEvaluationCycle
        dsimp only
        have hmark : (List.finRange n).flatMap (fun i => List.replicate (0 : ℕ) i) = [] := by
          simp
        simp only [hmark, List.foldl_nil]
        have hChow : (Stack.exists_addEquiv_chowGroup_schemeStack ℂ (schemePower Y.over n).left
              (((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
                (tangentFirstChernClass Y.over
                  (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
                (n : ℤ) - 3 - ∑ i : Fin n, ((0 : ℕ) : ℤ))).choose.toAddMonoidHom =
            Stack.chowGroupSchemeStackHom ℂ (schemePower Y.over n).left
              (((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
                (tangentFirstChernClass Y.over
                  (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
                (n : ℤ) - 3 - ∑ i : Fin n, ((0 : ℕ) : ℤ)) :=
          Stack.chowGroupSchemeStackHom_eq_of_compat ℂ _ _ _
            (Stack.exists_addEquiv_chowGroup_schemeStack ℂ (schemePower Y.over n).left
              (((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
                (tangentFirstChernClass Y.over
                  (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
                (n : ℤ) - 3 - ∑ i : Fin n, ((0 : ℕ) : ℤ))).choose_spec
        rw [hChow]
      rw [hdesc0]
      dsimp only [Stack.evaluationCycleClass]
      congr 1
      refine (hcast _ _ hk _).trans ?_
      congr 1
      exact hteleq _ _ hk
    · rw [hcycle, hd]
      exact Int.natCast_nonneg d

/-- The numerical-degree rational descendant correlator at exponent zero is the sum of its
fixed-class values over the finite set of represented homology classes. -/
@[blueprint "HodgeAtoms.descendantCorrelators_snd_apply"]
theorem descendantCorrelators_snd_apply
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (c : effectiveNumericalCurveClasses Y.structureMap)
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n (fun _ => 0)).2 c α =
      ∑ β ∈ (representedStableMapHomologyClasses_finite Y c).toFinset,
        (descendantCorrelators Y n (fun _ => 0)).1 β α := by
  unfold descendantCorrelators
  rfl

/-- For arbitrary cotangent-line powers, the numerical-degree rational descendant correlator
is the sum of its fixed-class values over the finite set of represented homology classes. -/
@[blueprint "HodgeAtoms.descendantNumericalCorrelator_eq_sum"]
theorem descendantNumericalCorrelator_eq_sum
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (xs : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n b).2 d xs =
      ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
        (descendantCorrelators Y n b).1 β xs := by
  rw [descendantCorrelators.eq_def]

/-- At numerical class zero, the only represented homology class is zero, so the
numerical descendant correlator equals the fixed zero-class correlator. -/
@[blueprint "HodgeAtoms.descendantNumericalCorrelator_zero"]
theorem descendantNumericalCorrelator_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (xs : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n b).2 0 xs = (descendantCorrelators Y n b).1 0 xs := by
  rw [descendantNumericalCorrelator_eq_sum, fiber_zero]
  simp

/-- With fewer than three markings and numerical class zero, the rational descendant
correlator vanishes for every choice of cotangent powers. -/
@[blueprint "HodgeAtoms.descendantCorrelators_two_unstable"]
theorem descendantCorrelators_two_unstable
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : n < 3) (b : Fin n → ℕ) :
    (descendantCorrelators Y n b).2 0 = 0 := by
  classical
  funext xs
  rw [descendantNumericalCorrelator_zero]
  have hPoints := stableMap_points_empty_of_no_complex_family Y n 0
    (degreeZero_unstable_no_complex_family Y n hn)
  haveI : IsEmpty (Stack.StackPoints (Stack.stableMapDMRealization Y n 0).X) := hPoints
  have hSub : ∀ m : ℤ, Subsingleton
      (Stack.rationalChowGroup (Stack.stableMapDMRealization Y n 0).X m) :=
    fun m => Stack.rationalChowGroup_subsingleton_of_isEmpty _ m
  have hcycle : descendantEvaluationCycle Y n 0 b = 0 := by
    unfold descendantEvaluationCycle
    dsimp only
    have hz : ∀ {m : ℤ}
        (x : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n 0).X m), x = 0 :=
      fun {m} x => @Subsingleton.elim _ (hSub m) x 0
    simp only [hz, map_zero, LinearMap.zero_apply]
  have hmatch {A : Type} (z : ℤ) (x : A)
      (F : ∀ k : ℕ, z = Int.ofNat k → A → ℚ)
      (hF : ∀ k (h : z = Int.ofNat k), F k h x = 0) :
      (match h : z with
        | Int.negSucc _ => fun _ => (0 : ℚ)
        | Int.ofNat k => F k h) x = 0 := by
    match z with
    | Int.negSucc _ => rfl
    | Int.ofNat k => exact hF k rfl
  have hmp0 : ∀ (z : ℤ) (m : ℕ) (hz : z = (m : ℤ)),
      (congrArg (fun w : ℤ => ↥(show ModuleCat ℚ from match w with
            | .ofNat mm => AlgebraicTopology.Singular.Homology ℚ
                (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * mm)
            | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) hz).mp
          (0 : (fun w : ℤ => ↥(show ModuleCat ℚ from match w with
            | .ofNat mm => AlgebraicTopology.Singular.Homology ℚ
                (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * mm)
            | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) z) = 0 := by
    intro z m hz
    subst hz
    rfl
  unfold descendantCorrelators
  dsimp only
  simp only [Pi.zero_apply]
  apply hmatch _ xs
  intro k hk
  simp only [hcycle, map_zero]
  convert map_zero _ using 2
  exact hmp0 _ _ hk
  infer_instance

end HodgeAtoms
