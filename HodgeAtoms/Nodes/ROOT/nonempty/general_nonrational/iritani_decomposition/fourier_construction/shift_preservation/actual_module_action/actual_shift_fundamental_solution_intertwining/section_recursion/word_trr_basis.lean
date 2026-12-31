module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra
import HodgeAtoms.Nodes.«def».iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.repr_degree
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_unitarity_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_word_trr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_trr_linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.convolution
public noncomputable section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)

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
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]

theorem wordTRRBasis
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap)] :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (L : ℕ) (b : Module.Basis (Fin (L+1)) (Polynomial ℂ) H)
        (deg : Fin (L+1) → ℕ), (∀ i q, q ≠ deg i → b i q = 0) →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap) (k : ℕ) (t i : Fin (L+1))
        (n : ℕ) (v : Fin n → Fin (L+1)),
      B.symm (cor d (k+1) (b t :: b i :: (List.finRange n).map (fun j => b (v j)))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ U : Finset (Fin n),
          (bulkKoszulSign (fun j => (deg (v j) : ℤ))
            (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get : Polynomial ℂ) •
          B.symm (cor p.2 k (B.symm (cor p.1 0 (b t :: b i ::
            (U.sort (· ≤ ·)).map (fun j => b (v j)))) ::
            (Uᶜ.sort (· ≤ ·)).map (fun j => b (v j)))) := by
  intro H B cor hin L b deg hb d k t i n v
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  classical
  apply sub_eq_zero.mp
  generalize hx : (B.symm (cor d (k+1) (b t :: b i :: (List.finRange n).map (fun j => b (v j)))) -
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ U : Finset (Fin n),
          (bulkKoszulSign (fun j => (deg (v j) : ℤ))
            (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get : Polynomial ℂ) •
          B.symm (cor p.2 k (B.symm (cor p.1 0 (b t :: b i ::
            (U.sort (· ≤ ·)).map (fun j => b (v j)))) ::
            (Uᶜ.sort (· ≤ ·)).map (fun j => b (v j))))) = x
  let s := 2 + TopologicalSpace.dim W.scheme + Finset.univ.sup (fun j => (b.repr x j).natDegree)
  obtain ⟨Y,hY,M,hM,Bs,cs,incl,res,c,bs,hOrd,hincl,hdown,hsur,hc,hP,hC,_,_,hbs⟩ :=
    geometricBorelStage_models W L b deg hb B cor hin s (by unfold s; omega) (by unfold s; omega)
  letI := hY
  let ample : AmpleRealDivisorClass Y.scheme := ⟨1, one_pos, fun _ => M, fun _ => hM, fun _ => 1, fun _ => one_pos⟩
  letI := effectiveCurveAntidiagonal Y.structureMap ample
  apply stage_no_kernel B Bs res c hP hc b
  · intro j
    exact le_trans (Finset.le_sup (f := fun u => (b.repr x u).natDegree) (Finset.mem_univ j))
      (Nat.le_add_left _ _)
  rw [← hx, map_sub, sub_eq_zero]
  let N := (s+1)*(L+1)
  let e : Fin (L+1) → Fin N := fun j => finProdFinEquiv ((0 : Fin (s+1)),j)
  let ds : Fin N → ℕ := fun a =>
    let p : Fin (s+1) × Fin (L+1) := finProdFinEquiv.symm a
    deg p.2 + 2*p.1.val
  have hdeg (j : Fin (s+1)) (a : Fin (L+1)) :
      ds (finProdFinEquiv (j,a)) = deg a + 2*j.val := by simp only [ds, Equiv.symm_apply_apply]
  have hhom : ∀ j : Fin N, ∃ y, bs j = DirectSum.of
      (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (ds j) y := by
    intro j
    obtain ⟨⟨m,a⟩,rfl⟩ := (finProdFinEquiv (m := s+1) (n := L+1)).surjective j
    rw [hdeg]
    exact (hbs m a).2
  have he (j) : bs (e j) = res (b j) := by simpa [e] using (hbs 0 j).1
  have hd (j) : ds (e j) = deg j := by simp [e, hdeg]
  have hcor (p) (j : ℕ) (l : List H) :
      res (B.symm (cor p j l)) = Bs.symm (cs (incl p) j (l.map res)) :=
    stage_symm B Bs res hsur c s hP _ _ (hC p j l)
  have hsz (r : ℤ) (y : H) : res ((r : Polynomial ℂ) • y) = (r : ℂ) • res y := by
    rw [Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]
  have ho : ∀ (m : ℕ) (w : Fin m → Fin N) (z),
      cs (incl d) (k+1) (bs (e t) :: bs (e i) :: (List.finRange m).map (fun j => bs (w j))) z =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (incl d), ∑ U : Finset (Fin m),
        (bulkKoszulSign (fun j => (ds (w j) : ℤ))
          (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get : ℂ) *
        cs p.2 k (Bs.symm (cs p.1 0 (bs (e t) :: bs (e i) ::
          (U.sort (· ≤ ·)).map (fun j => bs (w j)))) ::
          (Uᶜ.sort (· ≤ ·)).map (fun j => bs (w j))) z := by
    intro m w z
    generalize hw : List.ofFn w = l
    have hm : l.length = m := by rw [← hw, List.length_ofFn]
    subst m
    have hw' : w = l.get := List.ofFn_injective (hw.trans (List.ofFn_get l).symm)
    subst w
    have h := ordinary_word_trr Y bs ds (fun j => decide (ds j % 2 = 1)) (fun _ => rfl)
      hhom Bs cs hOrd (incl d) k (e t) (e i) l z
    rw [show (List.finRange l.length).map (fun j => bs (l.get j)) = l.map bs from by
      rw [← Function.comp_def, ← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]]
    simpa only [List.map_map, Function.comp_def] using h
  apply Bs.injective
  apply LinearMap.ext
  intro z
  have h := ho n (e ∘ v) z
  rw [fsUnit_stage_sum_antidiagonal incl hincl (map_add incl) hdown d] at h
  simp only [map_sum, hsz, hcor, List.map_cons, List.map_map, Function.comp_def,
    Bs.apply_symm_apply, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [Function.comp_apply, he, hd] at h
  exact h

end HodgeAtoms
