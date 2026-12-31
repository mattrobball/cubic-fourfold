module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.degree_two_letters
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.arity
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Data.List.OfFn

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Transport Poincaré duality and curry the last argument of the complex
descendant correlator to obtain the ordinary fundamental solution data. -/
theorem exists_ordinaryFundamentalSolutionInputs (Y : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I]
    (basis : Module.Basis I ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let D := effectiveNumericalCurveClasses Y.structureMap
    ∃ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor := by
  intro H D
  let T := TopCat.of (ComplexPoint Y.over)
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let change : Hq →+ H := DirectSum.map (rationalToComplexCohomology T)
  let e := (complexBettiToTauCeti T).symm
  let eqQ : (⨁ n : ℕ, Singular.Cohomology ℚ T n) ≃ₗ[ℚ] Hq :=
    DirectSum.congrLinearEquiv fun n => (cochainModelComparison ℚ T n).toLinearEquiv
  letI : FiniteDimensional ℂ (⨁ n : ℕ, Singular.Cohomology ℂ T n) :=
    Module.Finite.of_basis (quantumPoincareBasis Y (basis.map eqQ.symm)).1
  let P := canonicalPoincarePairing Y
  let B : H ≃ₗ[ℂ] Module.Dual ℂ H := (e.trans (P.1.toDual P.2)).trans e.dualMap
  let F (d : D) (k n : ℕ) : _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin n => H) (Module.Dual ℂ H) :=
    (complexDescendantCorrelator Y (n + 1) (Fin.snoc (fun _ => 0) k) d).curryRight
  let cor (d : D) (k : ℕ) (xs : List H) := F d k xs.length xs.get
  have hof (d : D) (k n : ℕ) (xs : Fin n → H) : F d k n xs = cor d k (List.ofFn xs) := by
    have aux (ys : List H) (h : ys.length = n)
        (he : ∀ i, ys.get i = xs ⟨i.val, by omega⟩) : F d k n xs = cor d k ys := by
      subst n
      rw [← show ys.get = xs from funext he]
    exact aux _ List.length_ofFn (fun i => List.get_ofFn xs i)
  refine ⟨B, cor, ?_, fun d k n => ⟨F d k n, hof d k n⟩, ?_⟩
  · intro x y
    have h1 : change (1 : Hq) = (1 : H) := by
      dsimp only [change]
      rw [DirectSum.one_def, singularCohomology_gOne_eq, DirectSum.one_def,
        singularCohomology_gOne_eq, DirectSum.map_of, ChernPairing.changeQC_zeroOne]
    have ht : change ∘ ![x, y, (1 : Hq)] = ![change x, change y, (1 : H)] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact h1
    have hc := complexDescendantCorrelator_rational Y 3 (fun _ => 0) 0 ![x, y, 1]
    rw [complexDescendantCorrelator_zero_eq_numericalPrimaryCorrelator, ht,
      (degree_zero_primary_correlators Y (TopologicalSpace.dim Y.over.left)).1, mul_one] at hc
    change (canonicalPoincarePairing Y).1 (e (change x)) (e (change y)) = _
    rw [canonicalPoincarePairing_apply, ← hc]
    dsimp only [e]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  · intro d k xs b
    let v : Fin (xs.length + 1) → Hq := Fin.snoc xs.get b
    let p : Fin (xs.length + 1) → ℕ := Fin.snoc (fun _ : Fin xs.length => 0) k
    have hv : change ∘ v = Fin.snoc (change ∘ xs.get) (change b) := by
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp [v]
    have hx : List.ofFn (change ∘ xs.get) = xs.map change := by
      rw [← List.map_ofFn, List.ofFn_get]
    have hval : cor d k (xs.map change) (change b) =
        ((descendantCorrelators Y (xs.length + 1) p).2 d v : ℚ) := by
      rw [← hx, ← hof, ← complexDescendantCorrelator_rational, hv]
      exact MultilinearMap.curryRight_apply _ _ _
    refine hval.trans (congrArg (fun q : ℚ => (q : ℂ)) ?_)
    apply descendantCorrelators_snd_cast d (by simp)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [p]
      · intro j
        simp [p, j.isLt.ne]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [v, List.getElem_append_right]
      · intro j
        simp [v, List.getElem_append_left j.isLt]

end HodgeAtoms
