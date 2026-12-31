module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.weight_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.target_weight.api

/-!
The completed target ring of the blowup does not depend on the choice of a positive weight on the
curve classes.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The target package of the blowup is the graded completion for some nonnegative weight on the
curve classes. -/
theorem exists_blowupTargetCompletion_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ T : Grp (Over S), ModObj T.X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))}
    (g : degenerationGeometry X.over I model)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (d : {a : ℕ // 0 < a} → ℕ) :
    ∃ (wt : (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr codimension model g).2.1.1 →+ ℝ)
      (hwt : ∀ β, 0 ≤ wt β),
      blowupTargetCompletion (K := ℂ) ℂ X.over I r hr codimension model g ω d =
      ⟨(equivariantCurveLattice (K := ℂ) ℂ X.over I r hr codimension model g).2.1.1,
        (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr codimension model g).1.2.2.2.comp
          (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr codimension model g).2.1.1.subtype,
        wt,
        @coneBulkGradedCompletion ℂ inferInstance (blowupLaurent ℂ (r : ℤ)).1
          (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
          (blowupLaurent ℂ (r : ℤ)).2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.1
          (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.2.2.1
          (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr codimension model g).2.1.1 inferInstance
          ((equivariantCurveLattice (K := ℂ) ℂ X.over I r hr codimension model g).1.2.2.2.comp
            (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr codimension model g).2.1.1.subtype)
          wt hwt d⟩ := by
  refine (exists_isBlowupAmpleCurveWeight X.over I r hr codimension g ω).imp fun wt h => ?_
  exact ⟨h.1, blowupTargetCompletion_eq_of_ampleWeight X.over I r hr codimension model g ω d wt h.1 h.2⟩

end HodgeAtoms
