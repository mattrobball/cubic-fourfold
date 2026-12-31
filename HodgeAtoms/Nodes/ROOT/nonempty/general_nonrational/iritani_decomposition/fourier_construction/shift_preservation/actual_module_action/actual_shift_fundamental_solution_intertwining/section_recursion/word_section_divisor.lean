module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_expansion.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.numerical_pairing_represented
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_nonzero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character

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


/-- The divisor equation for the section invariants with one letter of degree two. -/
@[blueprint "HodgeAtoms.seidelWordSection_divisor"]
theorem seidelWordSection_divisor (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (d : MasterCurveCoordinate N₁[X.over])
      (a b : BorelCohomologyRing F[X, I] ℂ), d.cocharacter = k →
      seidelWordSection X I r hr hcodim g k d a
        [DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] j : Type)) 2 ξ] b =
      MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d) *
        seidelWordSection X I r hr hcodim g k d a [] b := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro ξ d a b hd
  set E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  set sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
    (masterCurveCoordinates X.over I r hr hcodim g).symm d
  set ξH : BorelCohomologyRing F[X, I] ℂ :=
    DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] j : Type)) 2 ξ
  set g0 := seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] a) with hg0
  set gI := seidelGysinInfinity k F[X, I]
    (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b)) with hgI
  set hb := seidelBulkLift k F[X, I] ξH with hhb
  have hε0 : ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap,
      E.IsSectionClass ε sec → ε ≠ 0 := by
    exact fun _ h => E.isSectionClass_ne_zero h
  have hc : ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap,
      E.IsSectionClass ε sec → ∀ a' b' : ℤ,
      letI := loopCocharacterAction a' b' (ComplexPoint E.variety.over)
      letI := loopCocharacterAction_continuousSMul a' b' (ComplexPoint E.variety.over)
      equivariantDegreeTwoCharacter E.variety
        (torusBorelOneParameterRestriction a' b' (ComplexPoint E.variety.over)
          (E.classes hb) 2) ε =
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d := by
    intro ε hε a' b'
    letI := loopCocharacterAction a' b' (ComplexPoint E.variety.over)
    letI := loopCocharacterAction_continuousSMul a' b' (ComplexPoint E.variety.over)
    obtain ⟨φ, hφ, c, hc, _, hmem, hsec⟩ := (E.isSectionClass_iff ε sec).mp hε
    let B : borelGeneratedCurveSubgroup (W[X, I]).over := ⟨_, hmem⟩
    have hcoord : masterCurveCoordinates X.over I r hr hcodim g
        (QuotientAddGroup.mk B : EquivariantNumericalCurveGroup (W[X, I]).over) = d :=
      (congrArg (masterCurveCoordinates X.over I r hr hcodim g) hsec).trans
        ((masterCurveCoordinates X.over I r hr hcodim g).apply_symm_apply d)
    have hm := masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ B
    rw [hcoord] at hm
    letI : IsLocallyNoetherian E.variety.over.left := inferInstanceAs (IsLocallyNoetherian E.variety.scheme)
    letI : LocallyOfFiniteType (E.variety.over.left ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs (LocallyOfFiniteType E.variety.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim E.variety.over.left) E.variety.over.hom :=
      inferInstance
    letI : SecondCountableTopology (ComplexPoint E.variety.over) :=
      ComplexPoint.secondCountableTopology E.variety.over
    refine (equivariantDegreeTwoCharacter_apply E.variety _ ε).trans ?_
    have he := seidelBulkLift_fibre_class hk E ξ φ hφ a' b'
    refine Eq.trans ?_ hm.symm
    dsimp only at he ⊢
    rw [hhb, he]
    exact (numericalPairing_represented_singularKronecker E.variety.over
      (TopologicalSpace.dim E.variety.over.left) ε _ c hc).symm.trans
        (singularKronecker_integralToComplexHomology_naturality (E.toBorel φ hφ) ξ
          (IntegralKronecker.homologyComparison _ 2 c))
  have hh : E.classes hb ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) 2 := by
    apply SeidelVariety.classes_mem_degree
    apply seidelBulkLift_mem_degree
    intro q hq
    exact DirectSum.of_eq_of_ne _ _ _ hq
  have secE : ∀ (d' : MasterCurveCoordinate N₁[X.over]) (x : BorelCohomologyRing F[X, I] ℂ)
      (w : List (BorelCohomologyRing F[X, I] ℂ)) (y : BorelCohomologyRing F[X, I] ℂ),
      seidelWordSection X I r hr hcodim g k d' x w y =
        E.sectionCorrelator ((masterCurveCoordinates X.over I r hr hcodim g).symm d')
          (seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] x) ::
            w.map (seidelBulkLift k F[X, I]) ++
            [seidelGysinInfinity k F[X, I]
              (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] y))]) :=
    fun d' x w y => congrFun (congrFun (congrFun (congrFun
      (seidelWordSection_eq X I r hr hcodim g k) d') x) w) y
  rw [secE, secE,
    show E.sectionCorrelator sec (g0 :: [ξH].map (seidelBulkLift k F[X, I]) ++ [gI]) = _ from
      E.sectionCorrelator_finsum_expansion sec _,
    show E.sectionCorrelator sec (g0 :: ([] : List (BorelCohomologyRing F[X, I] ℂ)).map
        (seidelBulkLift k F[X, I]) ++ [gI]) = _ from E.sectionCorrelator_finsum_expansion sec _,
    mul_finsum]
  apply finsum_congr
  intro ε
  by_cases hε : E.IsSectionClass ε sec
  · rw [ite_eq_left hε, ite_eq_left hε]
    have hdiv := torusGromovWitten_list_divisor E.variety E.isLoopTorusAction ε
      (E.classes hb) hh (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d)
      (hc ε hε) [E.classes g0] [E.classes gI] (Or.inl (hε0 ε hε)) (by simp)
    show torusGromovWitten E.variety E.isLoopTorusAction [g0, hb, gI].length ε
        (fun i => E.classes (([g0, hb, gI] :
          List (torusBorelCohomology Bool (SeidelSpace k F[X, I]))).get i)) =
      MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d) *
        torusGromovWitten E.variety E.isLoopTorusAction [g0, gI].length ε
          (fun i => E.classes (([g0, gI] :
            List (torusBorelCohomology Bool (SeidelSpace k F[X, I]))).get i))
    have e3a : (fun i => E.classes (([g0, hb, gI] :
          List (torusBorelCohomology Bool (SeidelSpace k F[X, I]))).get i)) =
        (([g0, hb, gI].map E.classes).get) := by
      funext i
      fin_cases i <;> simp
    have e3b : (fun i => E.classes (([g0, gI] :
          List (torusBorelCohomology Bool (SeidelSpace k F[X, I]))).get i)) =
        (([g0, gI].map E.classes).get) := by
      funext i
      fin_cases i <;> simp
    rw [e3a, e3b]
    exact hdiv
  · rw [ite_eq_right hε, ite_eq_right hε, mul_zero]

end HodgeAtoms
