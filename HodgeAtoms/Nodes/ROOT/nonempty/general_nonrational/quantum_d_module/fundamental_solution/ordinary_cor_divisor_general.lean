module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cohomology_multilinear_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.numerical_pairing_represented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped MonObj Manifold DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
  [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
  [IsLocallyNoetherian Y.over.left]
  [LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ))]
  [SecondCountableTopology (ComplexPoint Y.over)]

local notation "H" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "T" => TopCat.of (ComplexPoint Y.over)

/-- The divisor equation for homogeneous complex descendant correlators with the
degree-two insertion at an arbitrary position, by induction on the position:
adjacent transpositions with the degree-two insertion have sign one. -/
theorem complexDescendantCorrelator_insert_divisor
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (eta : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    {n : ℕ} (hst : d ≠ 0 ∨ 3 ≤ n)
    (v : Fin n → H) (r : Fin n → ℕ)
    (gam : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r i)))
    (hv : ∀ i, v i = DirectSum.of _ (r i) (gam i))
    (p : Fin (n + 1)) :
    complexDescendantCorrelator Y (n + 1) (fun _ => 0) d
        (Fin.insertNth p (DirectSum.of _ 2 eta) v) =
      ((Classical.choose (numericalPairing Y.over
        (TopologicalSpace.dim Y.over.left)).2) eta d.1) *
        complexDescendantCorrelator Y n (fun _ => 0) d v := by
  revert v r gam hv
  induction p using Fin.induction with
  | zero =>
    intro v r gam hv
    have h0 : Fin.insertNth (0 : Fin (n + 1)) (DirectSum.of _ 2 eta) v =
        Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
          (DirectSum.of _ 2 eta) v := by
      funext i
      refine Fin.cases ?_ ?_ i <;> simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [h0]
    have h0gen : ∀ z : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
        Fin.insertNth (0 : Fin (n + 1)) (DirectSum.of _ 2 z) v =
          Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
            (DirectSum.of _ 2 z) v := by
      intro z
      funext i
      refine Fin.cases ?_ ?_ i <;> simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    -- Rational span data for `eta`.
    have htop := topological_duality (TopologicalSpace.dim Y.over.left) Y.over
    have hinst := htop.1.1
    have : CompactSpace (ComplexPoint Y.over) := hinst.1
    have : T2Space (ComplexPoint Y.over) := hinst.2.2.1
    have : IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim Y.over.left) → ℂ) ⊤
        (ComplexPoint Y.over) := hinst.2.2.2.2
    let : ChartedSpace (Fin (2 * TopologicalSpace.dim Y.over.left) → ℝ)
        (ComplexPoint Y.over) :=
      complexChartRealCharts _ _
    have hspan : Submodule.span ℂ
        (Set.range (rationalToComplexCohomology T 2)) = ⊤ :=
      compactManifold_rationalToComplex_span_eq_top
        (2 * TopologicalSpace.dim Y.over.left) (ComplexPoint Y.over) 2
    -- The identity on rational tail tuples, for all `eta` in the rational span.
    have hmem : ∀ (x : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) r)),
        complexDescendantCorrelator Y (n + 1) (fun _ => 0) d
            (Fin.cons (DirectSum.of _ 2 eta)
              (DirectSum.map (rationalToComplexCohomology T) ∘ x)) =
          ((Classical.choose (numericalPairing Y.over
            (TopologicalSpace.dim Y.over.left)).2) eta d.1) *
            complexDescendantCorrelator Y n (fun _ => 0) d
              (DirectSum.map (rationalToComplexCohomology T) ∘ x) := by
      intro x
      have heta : eta ∈ Submodule.span ℂ
          (Set.range (rationalToComplexCohomology T 2)) := by
        rw [hspan]
        exact Submodule.mem_top
      induction heta using Submodule.span_induction with
      | mem eta' hx =>
        obtain ⟨ρ, rfl⟩ := hx
        have hcons : (Fin.cons (DirectSum.of _ 2 (rationalToComplexCohomology T 2 ρ))
              (DirectSum.map (rationalToComplexCohomology T) ∘ x)) =
            DirectSum.map (rationalToComplexCohomology T) ∘
              Fin.cons (DirectSum.of _ 2 ρ) x := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [DirectSum.map_of]
        rw [hcons, complexDescendantCorrelator_rational, complexDescendantCorrelator_rational,
          descendantNumericalCorrelator_eq_sum, descendantNumericalCorrelator_eq_sum]
        simp only [Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβ => ?_
        have hβ' : β ∈ representedStableMapHomologyClasses Y.over d :=
          (Set.Finite.mem_toFinset _).mp hβ
        have hdiv := descendantDivisor Y n β
          (hst.imp (represented_homology_ne_zero_of_ne_zero Y d β hβ') (by omega))
          (fun _ => 0) ρ x
        have hsum0 : (∑ i : Fin n, if (fun _ => (0 : ℕ)) i = 0 then (0 : ℚ) else
            (descendantCorrelators Y n
              (Function.update (fun _ => (0 : ℕ)) i ((fun _ => (0 : ℕ)) i - 1))).1 β
              (Function.update x i (DirectSum.of _ 2 ρ * x i))) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          exact if_pos rfl
        have hψ : Fin.cons (0 : ℕ) (fun _ : Fin n => (0 : ℕ)) =
            (fun _ => (0 : ℕ) : Fin (n + 1) → ℕ) := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        rw [hψ] at hdiv
        rw [hdiv, hsum0, add_zero, Rat.cast_mul]
        congr 1
        have h1 : ((((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
              ℚ 2 ρ).hom
            ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
              (HodgeAtoms.IntegralKronecker.homologyComparison T 2 β)) : ℚ) : ℂ) =
            mixedKroneckerPairing ℂ T 2 (rationalToComplexCohomology T 2 ρ)
              ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
                (HodgeAtoms.IntegralKronecker.homologyComparison T 2 β)) := by
          rw [← eq_ratCast (algebraMap ℚ ℂ)]
          exact (HodgeAtoms.ChernPairing.changeQC_mixedKronecker T 2 ρ _).symm
        rw [h1, mixedKroneckerPairing_apply]
        have hcomp := rationalToKHomology_comp_general T 2
          (IntegralKronecker.homologyComparison T 2 β)
        change ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2
            (rationalToComplexCohomology T 2 ρ)).hom
            ((rationalToKHomology ℂ T 2).hom
              ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
                (HodgeAtoms.IntegralKronecker.homologyComparison T 2 β))) =
          (Classical.choose (numericalPairing Y.over
            (TopologicalSpace.dim Y.over.left)).2)
            (rationalToComplexCohomology T 2 ρ) d.1
        rw [hcomp]
        exact numericalPairing_represented_singularKronecker Y.over
          (TopologicalSpace.dim Y.over.left) d (rationalToComplexCohomology T 2 ρ) β hβ'
      | zero =>
        have hof0 : DirectSum.of
            (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) k)) 2
            (0 : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) 2)) = 0 := by
          rw [← DirectSum.lof_eq_of ℂ]
          exact map_zero _
        rw [hof0]
        have hz : (complexDescendantCorrelator Y (n + 1) (fun _ => 0) d)
            (Fin.cons (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
              (DirectSum.map (rationalToComplexCohomology T) ∘ x)) = 0 := by
          rw [← MultilinearMap.curryLeft_apply]
          simp
        rw [hz]
        simp only [map_zero, AddMonoidHom.zero_apply, zero_mul]
      | add a b _ _ iha ihb =>
        have hof : DirectSum.of
            (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) k)) 2 (a + b) =
            DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a + DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 b := by
          simp only [← DirectSum.lof_eq_of ℂ, map_add]
        rw [hof]
        have hupd : Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a + DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 b)
              (DirectSum.map (rationalToComplexCohomology T) ∘ x) =
            Function.update
              (Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a)
                (DirectSum.map (rationalToComplexCohomology T) ∘ x)) 0
              (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a + DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 b) := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [Function.update_self,
            Function.update_of_ne (Fin.succ_ne_zero _)]
        rw [hupd, MultilinearMap.map_update_add]
        have hupd2 : Function.update
              (Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a)
                (DirectSum.map (rationalToComplexCohomology T) ∘ x)) 0
              (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a) =
            Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a)
              (DirectSum.map (rationalToComplexCohomology T) ∘ x) := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [Function.update_self,
            Function.update_of_ne (Fin.succ_ne_zero _)]
        have hupd3 : Function.update
              (Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a)
                (DirectSum.map (rationalToComplexCohomology T) ∘ x)) 0
              (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 b) =
            Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 b)
              (DirectSum.map (rationalToComplexCohomology T) ∘ x) := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [Function.update_self,
            Function.update_of_ne (Fin.succ_ne_zero _)]
        rw [hupd2, hupd3, iha (h0gen a), ihb (h0gen b)]
        simp only [map_add, AddMonoidHom.add_apply]
        ring
      | smul r a _ iha =>
        have hof : DirectSum.of
            (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) k)) 2 (r • a) =
            r • DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a := by
          simp only [← DirectSum.lof_eq_of ℂ, map_smul]
        rw [hof]
        have hupd : Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (r • DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a)
              (DirectSum.map (rationalToComplexCohomology T) ∘ x) =
            Function.update
              (Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a)
                (DirectSum.map (rationalToComplexCohomology T) ∘ x)) 0
              (r • DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a) := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [Function.update_self,
            Function.update_of_ne (Fin.succ_ne_zero _)]
        rw [hupd, MultilinearMap.map_update_smul]
        have hupd2 : Function.update
              (Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a)
                (DirectSum.map (rationalToComplexCohomology T) ∘ x)) 0
              (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a) =
            Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 a)
              (DirectSum.map (rationalToComplexCohomology T) ∘ x) := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [Function.update_self,
            Function.update_of_ne (Fin.succ_ne_zero _)]
        rw [hupd2, iha (h0gen a)]
        simp only [map_smul, LinearMap.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    -- Multilinear extension in the tail tuple.
    have hFG : (complexDescendantCorrelator Y (n + 1) (fun _ => 0) d).curryLeft
          (DirectSum.of _ 2 eta) =
        ((Classical.choose (numericalPairing Y.over
          (TopologicalSpace.dim Y.over.left)).2) eta d.1) •
          complexDescendantCorrelator Y n (fun _ => 0) d := by
      apply ordinaryCohomology_multilinear_ext Y n
      intro x
      rw [MultilinearMap.curryLeft_apply, MultilinearMap.smul_apply, smul_eq_mul]
      exact hmem x
    calc complexDescendantCorrelator Y (n + 1) (fun _ => 0) d
            (Fin.cons (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
              (DirectSum.of _ 2 eta) v) =
          (complexDescendantCorrelator Y (n + 1) (fun _ => 0) d).curryLeft
            (DirectSum.of _ 2 eta) v := (MultilinearMap.curryLeft_apply _ _ _).symm
      _ = ((Classical.choose (numericalPairing Y.over
            (TopologicalSpace.dim Y.over.left)).2) eta d.1) *
            complexDescendantCorrelator Y n (fun _ => 0) d v := by
          rw [hFG, MultilinearMap.smul_apply, smul_eq_mul]
  | succ i ih =>
    intro v r gam hv
    set w := Fin.insertNth (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) i.succ (DirectSum.of _ 2 eta) v with hwdef
    set r' := Fin.insertNth (α := fun _ => ℕ) i.succ 2 r with hr'def
    have hw : ∀ j, w j = DirectSum.of _ (r' j) ((w j) (r' j)) := by
      intro j
      apply DirectSum.ext
      intro q
      by_cases hq : q = r' j
      · subst hq
        rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hq]
        by_cases hj : j = i.succ
        · subst hj
          have hr2 : r' i.succ = 2 := Fin.insertNth_apply_same _ _ _
          have hwj : w i.succ = DirectSum.of _ 2 eta := Fin.insertNth_apply_same _ _ _
          rw [hwj]
          exact DirectSum.of_eq_of_ne _ _ _ (fun h => hq (h.trans hr2.symm))
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := i.succ) hj
          have hwj : w j = v k := by
            rw [← hk]
            exact Fin.insertNth_apply_succAbove _ _ _ _
          have hrj : r' j = r k := by
            rw [← hk]
            exact Fin.insertNth_apply_succAbove _ _ _ _
          rw [hwj, hv k]
          exact DirectSum.of_eq_of_ne _ _ _ (fun h => hq (h.trans hrj.symm))
    have hσsucc : ∀ j : Fin n,
        Equiv.swap i.castSucc i.succ (i.castSucc.succAbove j) =
          i.succ.succAbove j := by
      intro j
      rcases lt_trichotomy j.val i.val with h1 | h1 | h1
      · have h2 : (i.castSucc).succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by change j.val < i.val; exact h1)
        have h3 : (i.succ).succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by change j.val < i.val + 1; omega)
        rw [h2, h3]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h
          have := congrArg Fin.val h
          simp only [Fin.val_castSucc] at this
          omega
        · intro h
          have := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_succ] at this
          omega
      · have hji : j = i := Fin.ext h1
        rw [hji]
        have h2 : (i.castSucc).succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by exact le_refl _)
        have h3 : (i.succ).succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by change i.val < i.val + 1; omega)
        rw [h2, h3, Equiv.swap_apply_right]
      · have h2 : (i.castSucc).succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ j.val; omega)
        have h3 : (i.succ).succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by change i.val + 1 ≤ j.val; omega)
        rw [h2, h3]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h
          have := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_castSucc] at this
          omega
        · intro h
          have := congrArg Fin.val h
          simp only [Fin.val_succ] at this
          omega
    have hperm : complexDescendantCorrelator Y (n + 1) (fun _ => 0) d
          (w ∘ Equiv.swap i.castSucc i.succ) =
        complexDescendantCorrelator Y (n + 1) (fun _ => 0) d w := by
      have h := complexDescendantCorrelator_perm_homogeneous Y (n + 1) d
        (Equiv.swap i.castSucc i.succ) r' (fun j => (w j) (r' j))
      have hfun1 : (fun j => DirectSum.of _ (r' (Equiv.swap i.castSucc i.succ j))
          ((w (Equiv.swap i.castSucc i.succ j))
            (r' (Equiv.swap i.castSucc i.succ j)))) =
          w ∘ Equiv.swap i.castSucc i.succ := funext fun j => (hw _).symm
      have hfun2 : (fun j => DirectSum.of _ (r' j) ((w j) (r' j))) = w := funext fun j => (hw j).symm
      rw [hfun1, hfun2] at h
      have hsign : ((HodgeAtoms.bulkKoszulSign (fun j => (r' j : ℤ))
          (Equiv.swap i.castSucc i.succ) : ℂ)) = 1 := by
        rw [bulkKoszulSign_swap_adjacent _ i.castSucc i.succ (by simp)]
        have hr2 : r' i.succ = 2 := Fin.insertNth_apply_same _ _ _
        have h2 : ¬ Odd (r' i.succ : ℤ) := by
          rw [hr2]
          rintro ⟨k, hk⟩
          omega
        simp [h2]
      rw [hsign, one_mul] at h
      exact h
    set v' := Fin.removeNth i.castSucc (w ∘ Equiv.swap i.castSucc i.succ) with hv'def
    have hv'val : ∀ j, v' j = w (i.succ.succAbove j) := by
      intro j
      rw [hv'def, Fin.removeNth_apply, Function.comp_apply, hσsucc j]
    have hv' : ∀ j, v' j = DirectSum.of _ (r j) ((v' j) (r j)) := by
      intro j
      apply DirectSum.ext
      intro q
      by_cases hq : q = r j
      · subst hq
        rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hq, hv'val j, hw (i.succ.succAbove j)]
        exact DirectSum.of_eq_of_ne _ _ _
          (fun h => hq (h.trans (Fin.insertNth_apply_succAbove _ _ _ _)))
    have hih := ih v' r (fun j => (v' j) (r j)) hv'
    have hins : Fin.insertNth (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) i.castSucc (DirectSum.of _ 2 eta) v' =
        w ∘ Equiv.swap i.castSucc i.succ := by
      rw [hv'def, Fin.insertNth_removeNth]
      funext j
      by_cases hj : j = i.castSucc
      · subst hj
        rw [Function.update_self]
        simp [Function.comp_apply, Equiv.swap_apply_left, hwdef,
          Fin.insertNth_apply_same]
      · rw [Function.update_of_ne hj]
    have hv'v : v' = v := by
      funext j
      rw [hv'val j]
      exact Fin.insertNth_apply_succAbove _ _ _ _
    rw [← hperm, ← hins, hih, hv'v]

/-- The divisor equation for ordinary descendant correlators with the degree-two
insertion at an arbitrary position in the list. -/
theorem ordinaryCor_divisor_insert
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (ξ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (l r : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hn : d ≠ 0 ∨ 3 ≤ (l ++ r).length) (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d 0 (l ++ DirectSum.of _ 2 ξ :: r) y =
      ((Classical.choose (numericalPairing Y.over
        (TopologicalSpace.dim Y.over.left)).2) ξ d.1) * cor d 0 (l ++ r) y := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have hof0 : (DirectSum.of _ 2 (0 : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)) :
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) = 0 := by
      rw [← DirectSum.lof_eq_of ℂ]
      exact map_zero _
    rw [hof0]
    have hz : cor d 0 (l ++ (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: r) y = 0 := by
      have h0 := ordinaryCor_smul_insert Y B cor hIn d 0 l r (0 : ℂ)
        (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      rw [zero_smul, zero_smul] at h0
      simpa using LinearMap.congr_fun h0 y
    rw [hz]
    simp only [map_zero, AddMonoidHom.zero_apply, zero_mul]
  · -- The homogeneous expansion.
    classical
    have hm1 : (l ++ DirectSum.of _ 2 ξ :: r).length = ((l ++ r).length + 1) := by
      simp only [List.length_append, List.length_cons]
      omega
    have hψ : Fin.snoc (fun _ : Fin ((l ++ r).length + 1) => (0 : ℕ)) 0 =
        (fun _ => (0 : ℕ) : Fin (((l ++ r).length + 1) + 1) → ℕ) := by
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp
    have hL : cor d 0 (l ++ DirectSum.of _ 2 ξ :: r) y =
        complexDescendantCorrelator Y (((l ++ r).length + 1) + 1) (fun _ => 0) d
          (Fin.snoc (fun j => (l ++ DirectSum.of _ 2 ξ :: r).get (Fin.cast hm1.symm j)) y) := by
      have hofFn : List.ofFn (fun j => (l ++ DirectSum.of _ 2 ξ :: r).get
            (Fin.cast hm1.symm j)) = l ++ DirectSum.of _ 2 ξ :: r := by
        apply List.ext_getElem
        · simp [hm1, List.length_append]
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          congr 1
      have h1 := ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0 ((l ++ r).length + 1)
        (fun j => (l ++ DirectSum.of _ 2 ξ :: r).get (Fin.cast hm1.symm j)) y
      rw [hofFn, hψ] at h1
      exact h1
    have hR : cor d 0 (l ++ r) y =
        complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
          (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) := by
      have hψ' : Fin.snoc (fun _ : Fin (l ++ r).length => (0 : ℕ)) 0 =
          (fun _ => (0 : ℕ)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      have h1 := ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0
        (l ++ r).length ((l ++ r).get) y
      rw [List.ofFn_get, hψ'] at h1
      exact h1
    set vfull : Fin (((l ++ r).length + 1) + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      Fin.snoc (fun j => (l ++ DirectSum.of _ 2 ξ :: r).get (Fin.cast hm1.symm j)) y with hvfull
    set px : Fin (((l ++ r).length + 1) + 1) := ⟨l.length, by simp only [List.length_append]; omega⟩ with hpx
    have hvp : vfull px = DirectSum.of _ 2 ξ := by
      have hp1 : px = Fin.castSucc ⟨l.length, by simp only [List.length_append]; omega⟩ :=
        Fin.ext rfl
      rw [hvfull, hp1, Fin.snoc_castSucc]
      show (l ++ DirectSum.of _ 2 ξ :: r).get _ = DirectSum.of _ 2 ξ
      rw [List.get_eq_getElem]
      show (l ++ DirectSum.of _ 2 ξ :: r)[l.length]'(by
        simp only [List.length_append, List.length_cons]; omega) =
          DirectSum.of _ 2 ξ
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    have hexp : ∀ i, vfull i =
        ∑ q ∈ (vfull i).support, DirectSum.of _ q ((vfull i) q) :=
      fun i => (DirectSum.sum_support_of (vfull i)).symm
    have hFexpand : complexDescendantCorrelator Y (((l ++ r).length + 1) + 1) (fun _ => 0) d vfull =
        ∑ e ∈ Fintype.piFinset (fun i => (vfull i).support),
          complexDescendantCorrelator Y (((l ++ r).length + 1) + 1) (fun _ => 0) d
            (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i))) := by
      have hcong : complexDescendantCorrelator Y (((l ++ r).length + 1) + 1) (fun _ => 0) d vfull =
          complexDescendantCorrelator Y (((l ++ r).length + 1) + 1) (fun _ => 0) d
            (fun i => ∑ q ∈ (vfull i).support, DirectSum.of _ q ((vfull i) q)) :=
        congrArg _ (funext hexp)
      rw [hcong]
      exact MultilinearMap.map_sum_finset _ _ _
    have hper : ∀ e ∈ Fintype.piFinset (fun i => (vfull i).support),
        complexDescendantCorrelator Y (((l ++ r).length + 1) + 1) (fun _ => 0) d
            (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i))) =
          ((Classical.choose (numericalPairing Y.over
            (TopologicalSpace.dim Y.over.left)).2) ξ d.1) *
            complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
              (Fin.removeNth px (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i)))) := by
      intro e he
      have hep : e px = 2 := by
        have hmem : e px ∈ (vfull px).support := Fintype.mem_piFinset.mp he px
        rw [hvp, DFinsupp.mem_support_iff] at hmem
        by_contra hne
        exact hmem (DirectSum.of_eq_of_ne _ _ _ hne)
      have hγp : (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i))) px =
          DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 ξ := by
        show DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e px) ((vfull px) (e px)) = DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 ξ
        rw [hep, hvp, DirectSum.of_eq_same]
      have hins : Fin.insertNth px (DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 ξ)
            (Fin.removeNth px (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i)))) =
          (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i))) := by
        rw [← hγp, Fin.insertNth_removeNth]
        funext i
        by_cases hi : i = px
        · subst hi
          rw [Function.update_self]
        · rw [Function.update_of_ne hi]
      have hvT : ∀ j, (Fin.removeNth px
            (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i)))) j =
          DirectSum.of _ ((Fin.removeNth px e) j)
            (((Fin.removeNth px (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i)))) j)
              ((Fin.removeNth px e) j)) := by
        intro j
        apply DirectSum.ext
        intro q
        by_cases hq : q = (Fin.removeNth px e) j
        · subst hq
          rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ hq, Fin.removeNth_apply]
          have h2 : (Fin.removeNth px e) j = e (px.succAbove j) := Fin.removeNth_apply _ _ _
          exact DirectSum.of_eq_of_ne _ _ _ (fun h => hq (h.trans h2.symm))
      have hstT : d ≠ 0 ∨ 3 ≤ ((l ++ r).length + 1) := by
        rcases hn with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have hT := complexDescendantCorrelator_insert_divisor Y d ξ
        (n := ((l ++ r).length + 1)) hstT
        (Fin.removeNth px (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i))))
        (Fin.removeNth px e)
        (fun j => ((Fin.removeNth px (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i)))) j)
          ((Fin.removeNth px e) j)) hvT px
      rw [hins] at hT
      exact hT
    -- Reindex the sum: removing the  slot.
    have hvR : ∀ j, (Fin.removeNth px vfull) j = (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) j := by
      intro j
      rw [Fin.removeNth_apply]
      by_cases hj : j.val < l.length
      · have h2 : px.succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by change j.val < l.length; exact hj)
        have h3 : j ≠ Fin.last (l ++ r).length := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_last] at hv
          simp only [List.length_append] at hv
          omega
        obtain ⟨j', hj'⟩ : ∃ j' : Fin (((l ++ r).length + 1) - 1), Fin.castSucc j' = j := by
          refine ⟨⟨j.val, by simp only [List.length_append]; omega⟩, Fin.ext rfl⟩
        rw [h2, ← hj']
        show (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (fun j => (l ++ DirectSum.of _ 2 ξ :: r).get
            (Fin.cast hm1.symm j)) y) (Fin.castSucc (Fin.castSucc j')) =
          (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) (Fin.castSucc j')
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        show (l ++ DirectSum.of _ 2 ξ :: r).get _ = (l ++ r).get _
        rw [List.get_eq_getElem, List.get_eq_getElem]
        have hj'val : j'.val = j.val := by
          have h2 := congrArg Fin.val hj'
          simpa using h2
        have hidx : (Fin.cast hm1.symm (Fin.castSucc j')).val = j.val := hj'val
        simp only [hidx, Fin.val_castSucc, hj'val]
        exact (List.getElem_append_left hj).trans (List.getElem_append_left hj).symm
      · by_cases hlast : j.val + 1 = ((l ++ r).length + 1)
        · have h2 : px.succAbove j = j.succ :=
            Fin.succAbove_of_le_castSucc (n := (l ++ r).length + 1) _ _ (by change l.length ≤ j.val; omega)
          have h3 : j.succ = Fin.last ((l ++ r).length + 1) := Fin.ext hlast
          have h4 : j = Fin.last (l ++ r).length := Fin.ext (show j.val = (l ++ r).length by simp only [List.length_append] at hlast ⊢; omega)
          rw [h2, h3, hvfull, Fin.snoc_last, h4, Fin.snoc_last]
        · have h2 : px.succAbove j = j.succ :=
            Fin.succAbove_of_le_castSucc (n := (l ++ r).length + 1) _ _ (by change l.length ≤ j.val; omega)
          obtain ⟨j', hj'⟩ : ∃ j' : Fin ((l ++ r).length + 1), Fin.castSucc j' = j.succ := by
            refine ⟨⟨j.val + 1, by
              have hjlt := j.isLt
              simp only [List.length_append] at hjlt hlast ⊢
              omega⟩, Fin.ext rfl⟩
          obtain ⟨j'', hj''⟩ : ∃ j'' : Fin (l ++ r).length, Fin.castSucc j'' = j := by
            refine ⟨⟨j.val, by
              have hjlt := j.isLt
              simp only [List.length_append] at hjlt hlast ⊢
              omega⟩, Fin.ext rfl⟩
          rw [h2, ← hj', ← hj'']
          show (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (fun j => (l ++ DirectSum.of _ 2 ξ :: r).get
              (Fin.cast hm1.symm j)) y) (Fin.castSucc j') =
            (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) (Fin.castSucc j'')
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          show (l ++ DirectSum.of _ 2 ξ :: r).get _ = (l ++ r).get _
          rw [List.get_eq_getElem, List.get_eq_getElem]
          have hj'val : j'.val = j.val + 1 := by
            have h2 := congrArg Fin.val hj'
            simp only [Fin.val_castSucc, Fin.val_succ] at h2
            exact h2
          have hj''val : j''.val = j.val := by
            have h2 := congrArg Fin.val hj''
            simp only [Fin.val_castSucc] at h2
            exact h2
          have hidx : (Fin.cast hm1.symm j').val = j.val + 1 := hj'val
          simp only [hidx, hj''val, List.getElem_append]
          rw [dif_neg (by omega), dif_neg hj]
          have h7 : j.val + 1 - l.length = (j.val - l.length) + 1 := by omega
          simp only [h7]
          rfl
    have hsum : ∑ e ∈ Fintype.piFinset (fun i => (vfull i).support),
          complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
            (Fin.removeNth px (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i)))) =
        complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
          (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) := by
      have hexpR : complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
            (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) =
          ∑ e' ∈ Fintype.piFinset (fun j => ((Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) j).support),
            complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
              (fun j => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e' j) (((Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) j) (e' j))) := by
        have hcong : complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
              (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) =
            complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
              (fun j => ∑ q ∈ ((Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) j).support,
                DirectSum.of _ q (((Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) j) q)) :=
          congrArg _ (funext fun j => (DirectSum.sum_support_of _).symm)
        rw [hcong]
        exact MultilinearMap.map_sum_finset _ _ _
      rw [hexpR]
      refine Finset.sum_bij (fun e _ => Fin.removeNth px e) ?_ ?_ ?_ ?_
      · intro e he
        rw [Fintype.mem_piFinset] at he ⊢
        intro j
        have h1 : (Fin.removeNth px e) j = e (px.succAbove j) := Fin.removeNth_apply _ _ _
        have h2 : ((Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) j).support =
            (vfull (px.succAbove j)).support := by
          rw [← hvR j]
          rfl
        rw [h1, h2]
        exact he _
      · intro e₁ he₁ e₂ he₂ h
        have hep1 : e₁ px = 2 := by
          have hmem : e₁ px ∈ (vfull px).support := Fintype.mem_piFinset.mp he₁ px
          rw [hvp, DFinsupp.mem_support_iff] at hmem
          by_contra hne
          exact hmem (DirectSum.of_eq_of_ne _ _ _ hne)
        have hep2 : e₂ px = 2 := by
          have hmem : e₂ px ∈ (vfull px).support := Fintype.mem_piFinset.mp he₂ px
          rw [hvp, DFinsupp.mem_support_iff] at hmem
          by_contra hne
          exact hmem (DirectSum.of_eq_of_ne _ _ _ hne)
        funext j
        by_cases hj : j = px
        · subst hj
          rw [hep1, hep2]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := px) hj
          have h2 := congrFun h k
          rw [Fin.removeNth_apply, Fin.removeNth_apply, hk] at h2
          exact h2
      · intro e' he'
        refine ⟨Fin.insertNth (α := fun _ => ℕ) px 2 e', ?_, Fin.removeNth_insertNth _ _ _⟩
        rw [Fintype.mem_piFinset] at he' ⊢
        intro j
        by_cases hj : j = px
        · subst hj
          rw [Fin.insertNth_apply_same, hvp, DFinsupp.mem_support_iff,
            DirectSum.of_eq_same]
          exact hξ0
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := px) hj
          have h1 : Fin.insertNth (α := fun _ => ℕ) px 2 e' j = e' k := by
            rw [← hk]
            exact Fin.insertNth_apply_succAbove _ _ _ _
          have hk2 := hvR k
          rw [Fin.removeNth_apply] at hk2
          rw [h1, ← hk, hk2]
          exact he' k
      · intro e he
        congr 1
        funext j
        have hk2 := hvR j
        rw [Fin.removeNth_apply] at hk2
        rw [Fin.removeNth_apply, Fin.removeNth_apply, hk2]
    calc cor d 0 (l ++ DirectSum.of _ 2 ξ :: r) y =
          complexDescendantCorrelator Y (((l ++ r).length + 1) + 1) (fun _ => 0) d vfull := hL
      _ = ∑ e ∈ Fintype.piFinset (fun i => (vfull i).support),
            complexDescendantCorrelator Y (((l ++ r).length + 1) + 1) (fun _ => 0) d
              (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i))) := hFexpand
      _ = ((Classical.choose (numericalPairing Y.over
              (TopologicalSpace.dim Y.over.left)).2) ξ d.1) *
            ∑ e ∈ Fintype.piFinset (fun i => (vfull i).support),
              complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
                (Fin.removeNth px (fun i => DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) ((vfull i) (e i)))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e he => hper e he
      _ = ((Classical.choose (numericalPairing Y.over
              (TopologicalSpace.dim Y.over.left)).2) ξ d.1) *
            complexDescendantCorrelator Y ((l ++ r).length + 1) (fun _ => 0) d
              (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l ++ r).get y) := by rw [hsum]
      _ = ((Classical.choose (numericalPairing Y.over
              (TopologicalSpace.dim Y.over.left)).2) ξ d.1) * cor d 0 (l ++ r) y := by
          rw [hR]

end HodgeAtoms
