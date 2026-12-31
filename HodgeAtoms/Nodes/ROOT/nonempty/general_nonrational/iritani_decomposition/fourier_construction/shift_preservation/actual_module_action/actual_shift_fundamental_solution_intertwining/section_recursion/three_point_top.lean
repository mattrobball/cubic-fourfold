module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.pairing_bijective.constant_term
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value
import HodgeAtoms.Nodes.change.geometricBorelDescendantValuePure
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.change.geometric_borel_zero_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.borelGlobalRes_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.pair_top_unit
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- In class zero, a triple of insertions whose product is a polynomial multiple of a class of top
degree has as value that polynomial times the ordinary integral of the class. -/
theorem IsGeometricBorelDescendantValue.of_top (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y)
    (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (hx : ∀ k, x k ≠ 0 → k = 2 * TopologicalSpace.dim Y.over.left) (c : ℂ)
    (hc : ordinaryPoincarePairing Y (borelGlobalRes (ComplexPoint Y.over) x) 1 = c)
    (v : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (q : Polynomial ℂ)
    (hv : (List.ofFn v).prod =
      Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) q * x) :
    IsGeometricBorelDescendantValue Y 3 0 v (fun _ => 0) (q * Polynomial.C c) := by
  obtain ⟨p, hp⟩ := exists_geometricBorelDescendantValue Y action 2 0 ![x, 1, 1] 0
  have hp' : IsGeometricBorelDescendantValue Y 3 0 ![x, 1, 1] (fun _ => 0) p := by
    simpa only [ite_self] using hp
  have h0 := geometricBorelPairing_constantTerm Y x 1 p hp'
  rw [borelGlobalRes_unit, hc] at h0
  have hpc : p = Polynomial.C c := by
    ext r
    rcases r with _ | r
    · rw [Polynomial.coeff_C_zero, h0]
    · rw [Polynomial.coeff_C_succ]
      refine geometricBorelDescendantValue_coeff_eq_zero_of_ne Y 0
        ![2 * TopologicalSpace.dim Y.over.left, 0, 0] (fun _ => 0) p hp' ?_ (r + 1) ?_
      · have h1 : ∀ k, (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) k ≠ 0 → k = 0 := by
          intro k hk
          by_contra hk0
          refine hk ?_
          rw [DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ hk0]
        intro i k hk
        fin_cases i
        · exact hx k hk
        · exact h1 k hk
        · exact h1 k hk
      · rw [map_zero, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        push_cast
        omega
  rw [hpc] at hp'
  refine IsGeometricBorelDescendantValue.zero_product Y _ v _ _
    (geometricBorelDescendantValue_smul Y 3 0 ![x, 1, 1] (fun _ => 0) 0 q _ hp') ?_
  rw [hv]
  refine (congrArg (fun w => (List.ofFn w).prod) (show _ =
    ![Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) q * x, 1, 1] from ?_)).trans ?_
  · funext i
    fin_cases i <;> rfl
  · simp [List.ofFn_succ]

/-- The ordinary pairing of a class of top degree with the unit is its value on the fundamental
class, with the dimension given by any number equal to it. -/
theorem ordinaryPoincarePairing_top_unit (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom] (h : TopologicalSpace.dim Y.over.left = N)
    (a : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * N)) :
    ordinaryPoincarePairing Y
        (DirectSum.of (fun q : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) (2 * N) a) 1 =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) (2 * N) a
        (rationalFundamentalClass N Y.over) := by
  subst h
  exact ordinaryPoincarePairing_integral_unit Y a

end HodgeAtoms
