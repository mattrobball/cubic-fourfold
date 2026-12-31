module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.exceptional_class_summand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_component_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_coordinate_zero
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api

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


/-- On ends supported on one fixed component the fixed-component side, in the class of the constant
sections over that component, is the integral over the component: the splittings over the other
components do not contribute. -/
@[blueprint "HodgeAtoms.seidelEndFixedSum_constant"]
theorem seidelEndFixedSum_constant (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ a ∈ masterComponentSupport X I g j, ∀ b ∈ masterComponentSupport X I g j,
      seidelEndFixedSum X I r hr hcodim g k B cor
          (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k) a b =
        seidelComponentForm X I r hr hcodim g k
          ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
          ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) j := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin a ha b hb
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  have lin := fun q a => borelWordSolution_linear W[X, I] action B cor hin q [] a 0 0
  let δ : Fin 3 → MasterCurveCoordinate N₁[X.over] :=
    fun j => masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k
  obtain ⟨m, _, hpos, _, _⟩ := seidelWordSection_energy X I r hr hcodim g k hk
  have hzero : κ[(0 : D[X, I])] = 0 := by
    rw [masterOrdinaryCoordinate_of_zero]
    exact map_zero _
  -- a class supported on the component `j` vanishes on the others
  have supp : ∀ c ∈ masterComponentSupport X I g j, ∀ i, i ≠ j →
      (let u := masterBorelRestrictionHom X.over I g
        ((1 : A) ⊗ₜ[P] (Polynomial.C c : BorelLoopCohomologyRing F[X, I] ℂ))
       (i = 0 → u.1 = 0) ∧ (i = 1 → u.2.1 = 0) ∧ (i = 2 → u.2.2 = 0)) := by
    intro c hc i hij
    have hc' := (mem_masterComponentSupport X I g j c).mp hc
    exact ⟨fun h => hc'.1 (fun e => hij (h.trans e.symm)),
      fun h => hc'.2.1 (fun e => hij (h.trans e.symm)),
      fun h => hc'.2.2 (fun e => hij (h.trans e.symm))⟩
  rw [seidelEndFixedSum_eq, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single ((0, 0) : D[X, I] × D[X, I])]
    · rw [(lin 0 a).2.2, (lin 0 b).2.2]
    · intro p hp hne
      rw [Set.Finite.mem_toFinset] at hp
      have hsum : κ[p.1] + κ[p.2] = 0 := hp.trans (sub_self _)
      have hm := congrArg m hsum
      rw [map_add, map_zero] at hm
      have nonneg : ∀ e : D[X, I], 0 ≤ m κ[e] := by
        intro e
        by_cases he : e = 0
        · rw [he, hzero, map_zero]
        · exact (hpos e he).le
      by_cases h1 : p.1 = 0
      · have h2 : p.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
        have := hpos _ h2
        have := nonneg p.1
        omega
      · have := hpos _ h1
        have := nonneg p.2
        omega
    · intro h
      refine (h ?_).elim
      rw [Set.Finite.mem_toFinset]
      show κ[(0 : D[X, I])] + κ[(0 : D[X, I])] = _
      rw [hzero, add_zero, sub_self]
  · intro i _ hij
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Set.Finite.mem_toFinset] at hp
    by_cases h1 : p.1 = 0
    · rw [h1, (lin 0 a).2.2]
      exact seidelComponentForm_eq_zero X I r hr hcodim g k i _ _ _ (Or.inl rfl) (supp a ha i hij)
    by_cases h2 : p.2 = 0
    · rw [h2, (lin 0 b).2.2]
      exact seidelComponentForm_eq_zero X I r hr hcodim g k i _ _ _ (Or.inr rfl) (supp b hb i hij)
    obtain ⟨hij', hy⟩ := masterSectionClass_splitting X I r hr hcodim g k hk i j hij p hp h1 h2
    obtain ⟨ξ, hξ1, hξ0⟩ := masterCurveDegreeTwoCharacter_infinity X I r hr hcodim g
    have wt : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) 1) ≠
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] i) 1) := by
      have e : (masterSectionClass .X 1 : MasterCurveCoordinate N₁[X.over]) =
          masterSectionClass .Xt 1 - MasterCurveCoordinate.mk 0 1 0 0 := by
        rw [masterSectionClass_X, masterSectionClass_Xt, eq_sub_iff_add_eq]
        apply (MasterCurveCoordinate.finAddEquiv N₁[X.over]).injective
        rw [map_add]
        simp only [MasterCurveCoordinate.finAddEquiv_apply, Prod.mk_add_mk, add_zero,
          Matrix.cons_add_cons, Matrix.empty_add_empty, neg_add_cancel]
      have hne := congrArg (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ) e
      rw [map_sub, hξ1] at hne
      rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro h
        change masterCurveDegreeTwoCharacter X I r hr hcodim g ξ (masterSectionClass .X 1) =
          masterCurveDegreeTwoCharacter X I r hr hcodim g ξ (masterSectionClass .Xt 1) at h
        have h' := hne.symm.trans h
        exact one_ne_zero (sub_eq_self.mp h')
      · intro h
        change masterCurveDegreeTwoCharacter X I r hr hcodim g ξ (masterSectionClass .Xt 1) =
          masterCurveDegreeTwoCharacter X I r hr hcodim g ξ (masterSectionClass .X 1) at h
        have h' := hne.symm.trans h.symm
        exact one_ne_zero (sub_eq_self.mp h')
    have line : ∀ q : D[X, I], κ[q] = MasterCurveCoordinate.mk 0 0 1 0 → ∀ p₁ p₂ : D[X, I],
        p₁ + p₂ = q → masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[p₁] = 0 := by
      intro q hq p₁ p₂ h
      rcases masterExceptionalClass_summand X I r hr hcodim g q p₁ p₂ h hq with h | h
      · rw [h, map_zero]
      · rw [h, hξ0]
    rcases hy with hy | hy
    · exact seidelComponentForm_eq_zero X I r hr hcodim g k i _ _ _ (Or.inl rfl)
        (borelWordSolution_component_vanishing X I r hr hcodim g B cor hin ξ p.1 j i
          (line _ hy) wt a ha)
    · exact seidelComponentForm_eq_zero X I r hr hcodim g k i _ _ _ (Or.inr rfl)
        (borelWordSolution_component_vanishing X I r hr hcodim g B cor hin ξ p.2 j i
          (line _ hy) wt b hb)
  · intro h
    exact (h (Finset.mem_univ j)).elim

end HodgeAtoms
