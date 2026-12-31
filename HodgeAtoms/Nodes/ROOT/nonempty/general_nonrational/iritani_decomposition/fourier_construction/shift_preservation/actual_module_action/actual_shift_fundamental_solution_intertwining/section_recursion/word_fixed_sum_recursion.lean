module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_three_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_semilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum_recursion_cases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_regroup_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_regroup_right
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_regroup
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import Mathlib.Data.Finset.Sort

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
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


/-- Recursion of the fixed-component side in the length of the word: it is the recursion of the
section invariants. -/
@[blueprint "HodgeAtoms.seidelWordFixedSum_recursion"]
theorem seidelWordFixedSum_recursion (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (a b : H) (na nb : ℕ), (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
      ∀ (d : MasterCurveCoordinate N₁[X.over]) (α : J) (w : List J) (s : Finset D[X, I]),
      (∀ e p q : D[X, I], ∀ j, κ[e] + κ[p] + κ[q] =
        d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k → e ∈ s) →
      let R := seidelWordFixedSum X I r hr hcodim g k B cor cls deg
      algebraMap P A (MvPolynomial.X false) * R d a (α :: w) b nb =
        ∑ e ∈ s, ∑ U : Finset (Fin w.length),
          let l := U.sort (· ≤ ·)
          let r := Uᶜ.sort (· ≤ ·)
          let u := l.map w.get
          let v := r.map w.get
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) (l ++ r).get : A) *
            (R (d - κ[e]) (B.symm (cor e 0 (a :: cls α :: u.map cls))) v b nb -
              (-1 : A) ^ (deg α * (u.map deg).sum + nb * (deg α + (v.map deg).sum)) *
                R (d - κ[e]) a u (B.symm (cor e 0 (b :: cls α :: v.map cls)))
                  (nb + deg α + (v.map deg).sum)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin J _ cls deg hcls a b na nb ha hb d α w s hs R
  have hscheme : (W[X, I]).scheme = (masterBlowupCentre X.over I).blowUp :=
    (rfl : (W[X, I]).scheme = (masterBlowup X.over I).left).trans (masterBlowup_left X.over I)
  have hω : AmpleRealDivisorClass (W[X, I]).scheme :=
    hscheme.symm ▸ Classical.choice (masterBlowup_exists_ample X.over I).2
  letI : Finset.HasAntidiagonal D[X, I] :=
    effectiveCurveAntidiagonal (W[X, I]).structureMap hω
  set CaseA : A := ∑ j, ∑ pq ∈ (seidelEffectiveCurveSplit_finite X I r hr hcodim g (d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)).toFinset, ∑ U : Finset (Fin w.length),
      ∑ pp ∈ Finset.antidiagonal pq.1, ∑ U2 : Finset (Fin (((U.sort (· ≤ ·)).map w.get).length)),
      ((((-1 : ℤ) ^ (nb * (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum) *
        bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) *
        bulkKoszulSign (fun i => (deg (((U.sort (· ≤ ·)).map w.get).get i) : ℤ))
          ((U2.sort (· ≤ ·) ++ U2ᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
        seidelComponentForm X I r hr hcodim g k
          (borelWordSolution W[X, I] B cor pp.2
            (((U2ᶜ.sort (· ≤ ·)).map ((U.sort (· ≤ ·)).map w.get).get).map cls)
            (B.symm (cor pp.1 0 (a :: cls α ::
              (((U2.sort (· ≤ ·)).map ((U.sort (· ≤ ·)).map w.get).get).map cls)))))
          (borelWordSolution W[X, I] B cor pq.2 (((Uᶜ.sort (· ≤ ·)).map w.get).map cls) b) j)
    with hCaseAdef
  set CaseB : A := ∑ j, ∑ pq ∈ (seidelEffectiveCurveSplit_finite X I r hr hcodim g (d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)).toFinset, ∑ U : Finset (Fin w.length),
      ∑ pp ∈ Finset.antidiagonal pq.2, ∑ V2 : Finset (Fin (((Uᶜ.sort (· ≤ ·)).map w.get).length)),
      -((((( -1 : ℤ) ^ (nb * (deg α + (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum)) *
        bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
          (((U.image Fin.succ).sort (· ≤ ·) ++ ((U.image Fin.succ)ᶜ.sort (· ≤ ·))).get) *
        bulkKoszulSign (fun i => (deg (((Uᶜ.sort (· ≤ ·)).map w.get).get i) : ℤ))
          ((V2.sort (· ≤ ·) ++ V2ᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
        seidelComponentForm X I r hr hcodim g k
          (borelWordSolution W[X, I] B cor pq.1 (((U.sort (· ≤ ·)).map w.get).map cls) a)
          (borelWordSolution W[X, I] B cor pp.2
            (((V2ᶜ.sort (· ≤ ·)).map ((Uᶜ.sort (· ≤ ·)).map w.get).get).map cls)
            (B.symm (cor pp.1 0 (b :: cls α ::
              (((V2.sort (· ≤ ·)).map ((Uᶜ.sort (· ≤ ·)).map w.get).get).map cls))))) j))
    with hCaseBdef
  have hLHS : algebraMap P A (MvPolynomial.X false) * R d a (α :: w) b nb = CaseA + CaseB := by
    show algebraMap P A (MvPolynomial.X false) *
        seidelWordFixedSum X I r hr hcodim g k B cor cls deg d a (α :: w) b nb = CaseA + CaseB
    simp only [seidelWordFixedSum_eq]
    rw [hCaseAdef, hCaseBdef, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsum_eq_sum_of_support_subset
      (s := (seidelEffectiveCurveSplit_finite X I r hr hcodim g
        (d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)).toFinset)]
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pq hpq => ?_
      rw [Set.Finite.mem_toFinset] at hpq
      have hcond : κ[pq.1] + κ[pq.2] =
          d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k := hpq
      rw [if_pos hcond, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U' => (0 : Fin (α :: w).length) ∈ U')]
      congr 1
      · refine Finset.sum_bij (fun U' _ => Finset.univ.filter (fun i => Fin.succ i ∈ U')) ?_ ?_ ?_ ?_
        · intro U' _
          exact Finset.mem_univ _
        · intro U1 h1 U2 h2 heq
          have h01 : (0 : Fin (α :: w).length) ∈ U1 := (Finset.mem_filter.mp h1).2
          have h02 : (0 : Fin (α :: w).length) ∈ U2 := (Finset.mem_filter.mp h2).2
          ext x
          rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
          · exact iff_of_true h01 h02
          · have h1i : i.succ ∈ U1 ↔ i ∈ Finset.univ.filter (fun i => Fin.succ i ∈ U1) := by
              simp [Finset.mem_filter]
            have h2i : i.succ ∈ U2 ↔ i ∈ Finset.univ.filter (fun i => Fin.succ i ∈ U2) := by
              simp [Finset.mem_filter]
            rw [h1i, h2i, heq]
        · intro U _
          refine ⟨insert 0 (U.image Fin.succ), ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩
          · ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp [Finset.mem_image, Fin.succ_inj, Fin.succ_ne_zero]
        · intro U' hU'
          have h0 : (0 : Fin (α :: w).length) ∈ U' := (Finset.mem_filter.mp hU').2
          have hU'eq : U' = insert 0
              ((Finset.univ.filter fun i => Fin.succ i ∈ U').image Fin.succ) := by
            ext x
            rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
            · exact iff_of_true h0 (Finset.mem_insert_self 0 _)
            · have h1i : i.succ ∈ U' ↔
                  i ∈ Finset.univ.filter (fun i => Fin.succ i ∈ U') := by
                simp [Finset.mem_filter]
              rw [h1i]
              simp [Finset.mem_image, Fin.succ_inj, Fin.succ_ne_zero]
          exact seidelWordFixedSum_caseA_term X I r hr hcodim g k B cor hin cls deg hcls
            a b na ha α w nb j pq (Finset.univ.filter fun i => Fin.succ i ∈ U') U' hU'eq
      · refine Finset.sum_bij (fun U' _ => Finset.univ.filter (fun i => Fin.succ i ∈ U')) ?_ ?_ ?_ ?_
        · intro U' _
          exact Finset.mem_univ _
        · intro U1 h1 U2 h2 heq
          have h01 : ¬ (0 : Fin (α :: w).length) ∈ U1 := (Finset.mem_filter.mp h1).2
          have h02 : ¬ (0 : Fin (α :: w).length) ∈ U2 := (Finset.mem_filter.mp h2).2
          ext x
          rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
          · exact iff_of_false h01 h02
          · have h1i : i.succ ∈ U1 ↔ i ∈ Finset.univ.filter (fun i => Fin.succ i ∈ U1) := by
              simp [Finset.mem_filter]
            have h2i : i.succ ∈ U2 ↔ i ∈ Finset.univ.filter (fun i => Fin.succ i ∈ U2) := by
              simp [Finset.mem_filter]
            rw [h1i, h2i, heq]
        · intro U _
          refine ⟨U.image Fin.succ, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp [Fin.succ_ne_zero]
          · ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp [Finset.mem_image, Fin.succ_inj]
        · intro U' hU'
          have h0 : ¬ (0 : Fin (α :: w).length) ∈ U' := (Finset.mem_filter.mp hU').2
          have hU'eq : U' =
              (Finset.univ.filter fun i => Fin.succ i ∈ U').image Fin.succ := by
            ext x
            rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
            · exact iff_of_false h0 (by simp [Fin.succ_ne_zero])
            · have h1i : i.succ ∈ U' ↔
                  i ∈ Finset.univ.filter (fun i => Fin.succ i ∈ U') := by
                simp [Finset.mem_filter]
              rw [h1i]
              simp [Finset.mem_image, Fin.succ_inj]
          exact seidelWordFixedSum_caseB_term X I r hr hcodim g k B cor hin cls deg hcls
            a b nb hb α w j pq (Finset.univ.filter fun i => Fin.succ i ∈ U') U' hU'eq h0
    · intro pq hpq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      by_contra hcond
      exact hpq (if_neg hcond)
  have hadd (p q : D[X, I]) : κ[p + q] = κ[p] + κ[q] := by
    rw [masterEffectiveOrdinaryCoordinate_add]
    exact map_add (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm _ _
  have reduce (t : MasterCurveCoordinate N₁[X.over]) (x y : H) (v : List J) (m : ℕ) :
      seidelWordFixedSum X I r hr hcodim g k B cor cls deg t x v y m =
        ∑ j, ∑ pq ∈ (seidelEffectiveCurveSplit_finite X I r hr hcodim g
            (t - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)).toFinset,
          ∑ U : Finset (Fin v.length),
            (((-1 : ℤ) ^ (m * (((Uᶜ.sort (· ≤ ·)).map v.get).map deg).sum) *
              bulkKoszulSign (fun i => (deg (v.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
              seidelComponentForm X I r hr hcodim g k
                (borelWordSolution W[X, I] B cor pq.1 (((U.sort (· ≤ ·)).map v.get).map cls) x)
                (borelWordSolution W[X, I] B cor pq.2 (((Uᶜ.sort (· ≤ ·)).map v.get).map cls) y) j := by
    rw [seidelWordFixedSum_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsum_eq_sum_of_support_subset
      (s := (seidelEffectiveCurveSplit_finite X I r hr hcodim g
        (t - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)).toFinset)]
    · refine Finset.sum_congr rfl fun pq hpq => ?_
      rw [Set.Finite.mem_toFinset] at hpq
      exact if_pos hpq
    · intro pq hpq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact by_contra fun h => hpq (if_neg h)
  have hT1 : (∑ e ∈ s, ∑ U : Finset (Fin w.length),
      (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : A) *
        seidelWordFixedSum X I r hr hcodim g k B cor cls deg (d - κ[e])
          (B.symm (cor e 0 (a :: cls α :: ((U.sort (· ≤ ·)).map w.get).map cls)))
          ((Uᶜ.sort (· ≤ ·)).map w.get) b nb) = CaseA := by
    rw [hCaseAdef]
    simp only [reduce, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext e
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs =>
      arg 2
      ext e
      rw [Finset.sum_comm]
    refine (seidelCurveRegroup (fun e => κ[e]) hadd (seidelEffectiveCurveSplit_finite X I r hr hcodim g)
      d (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k) s (fun e p q => hs e p q j)
      (fun e p q =>
        ∑ U : Finset (Fin w.length),
          let v := (Uᶜ.sort (· ≤ ·)).map w.get
          let z := (U.sort (· ≤ ·)).map w.get
          ∑ V : Finset (Fin v.length),
            (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : A) *
              ((((-1 : ℤ) ^ (nb * (((Vᶜ.sort (· ≤ ·)).map v.get).map deg).sum) *
                bulkKoszulSign (fun i => (deg (v.get i) : ℤ)) ((V.sort (· ≤ ·) ++ Vᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
              seidelComponentForm X I r hr hcodim g k
                (borelWordSolution W[X, I] B cor p (((V.sort (· ≤ ·)).map v.get).map cls) (B.symm (cor e 0 (a :: cls α :: z.map cls))))
                (borelWordSolution W[X, I] B cor q (((Vᶜ.sort (· ≤ ·)).map v.get).map cls) b) j)) false).trans ?_
    refine Finset.sum_congr rfl fun pq _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ep _ => ?_
    simpa only [Finset.mul_sum, ↓reduceIte, Bool.false_eq_true] using seidelWordRegroupLeft w deg nb (fun z l r' =>
      seidelComponentForm X I r hr hcodim g k
        (borelWordSolution W[X, I] B cor ep.2 (l.map cls) (B.symm (cor ep.1 0 (a :: cls α :: z.map cls))))
        (borelWordSolution W[X, I] B cor pq.2 (r'.map cls) b) j)
  have hT2 : (∑ e ∈ s, ∑ U : Finset (Fin w.length),
      (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : A) *
        ((-1 : A) ^ (deg α * (((U.sort (· ≤ ·)).map w.get).map deg).sum +
            nb * (deg α + (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum)) *
          seidelWordFixedSum X I r hr hcodim g k B cor cls deg (d - κ[e])
            a ((U.sort (· ≤ ·)).map w.get)
            (B.symm (cor e 0 (b :: cls α :: ((Uᶜ.sort (· ≤ ·)).map w.get).map cls)))
            (nb + deg α + (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum))) = -CaseB := by
    rw [hCaseBdef]
    simp only [reduce, Finset.mul_sum, ← Finset.sum_neg_distrib, neg_neg]
    conv_lhs =>
      arg 2
      ext e
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs =>
      arg 2
      ext e
      rw [Finset.sum_comm]
    refine (seidelCurveRegroup (fun e => κ[e]) hadd (seidelEffectiveCurveSplit_finite X I r hr hcodim g)
      d (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k) s (fun e p q => hs e p q j)
      (fun e p q =>
        ∑ U : Finset (Fin w.length),
          let v := (U.sort (· ≤ ·)).map w.get
          let z := (Uᶜ.sort (· ≤ ·)).map w.get
          ∑ V : Finset (Fin v.length),
            (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : A) *
              ((-1 : A) ^ (deg α * (v.map deg).sum + nb * (deg α + (z.map deg).sum)) *
              ((((-1 : ℤ) ^ ((nb + deg α + (z.map deg).sum) * (((Vᶜ.sort (· ≤ ·)).map v.get).map deg).sum) *
                bulkKoszulSign (fun i => (deg (v.get i) : ℤ)) ((V.sort (· ≤ ·) ++ Vᶜ.sort (· ≤ ·)).get) : ℤ) : A) *
              seidelComponentForm X I r hr hcodim g k
                (borelWordSolution W[X, I] B cor p (((V.sort (· ≤ ·)).map v.get).map cls) a)
                (borelWordSolution W[X, I] B cor q (((Vᶜ.sort (· ≤ ·)).map v.get).map cls) (B.symm (cor e 0 (b :: cls α :: z.map cls)))) j))) true).trans ?_
    refine Finset.sum_congr rfl fun pq _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ep _ => ?_
    simpa only [Finset.mul_sum, ↓reduceIte, Bool.false_eq_true] using! seidelWordRegroupRight w deg α nb (fun z l r' =>
      seidelComponentForm X I r hr hcodim g k
        (borelWordSolution W[X, I] B cor pq.1 (l.map cls) a)
        (borelWordSolution W[X, I] B cor ep.2 (r'.map cls) (B.symm (cor ep.1 0 (b :: cls α :: z.map cls)))) j)
  rw [hLHS]
  show CaseA + CaseB = ∑ e ∈ s, ∑ U : Finset (Fin w.length),
      (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : A) *
        (seidelWordFixedSum X I r hr hcodim g k B cor cls deg (d - κ[e])
            (B.symm (cor e 0 (a :: cls α :: ((U.sort (· ≤ ·)).map w.get).map cls)))
            ((Uᶜ.sort (· ≤ ·)).map w.get) b nb -
          (-1 : A) ^ (deg α * (((U.sort (· ≤ ·)).map w.get).map deg).sum +
              nb * (deg α + (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum)) *
            seidelWordFixedSum X I r hr hcodim g k B cor cls deg (d - κ[e])
              a ((U.sort (· ≤ ·)).map w.get)
              (B.symm (cor e 0 (b :: cls α :: ((Uᶜ.sort (· ≤ ·)).map w.get).map cls)))
              (nb + deg α + (((Uᶜ.sort (· ≤ ·)).map w.get).map deg).sum))
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hT1, hT2, sub_neg_eq_add]

end HodgeAtoms
