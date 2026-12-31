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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.weight_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.package_equiv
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

/-- The completed cone-bulk ring with an integral energy on the curve classes is the target ring of the
blowup, with the same coefficients. -/
theorem exists_blowupTarget_weightChange
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (d : {a : ℕ // 0 < a} → ℕ) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (energy : QW →+ ℕ), (∀ b : ℕ, {β : QW | energy β < b}.Finite) →
      let data₀ := coneBulkGradedCompletion ℂ laur.carrier laur.grading
        laur.presentation.isInternal laur.presentation.one_mem laur.presentation.mul_mem
        QW (lat.1.2.2.2.comp QW.subtype) ((Nat.castAddMonoidHom ℝ).comp energy)
        (fun β => Nat.cast_nonneg (energy β)) d
      let data := (blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d).2.2.2
      ∃ e : coneBulkCompletedAlgebra data₀ ≃ₐ[ℂ] coneBulkCompletedAlgebra data,
        ∀ (β : QW) ν x, coneBulkCoefficient data β ν (e x) = coneBulkCoefficient data₀ β ν x := by
  intro lat QW laur energy hfin data₀ data
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  obtain ⟨wt, hwt, hT⟩ := exists_blowupTargetCompletion_eq X I r hr codimension g ω d
  have hfin' := (blowupTargetCompletion_weight_bounds ℂ X.over I r hr codimension _ g ω d).2
  have h0 := fun hT' => exists_equiv_of_package_eq laur.presentation.isInternal laur.presentation.one_mem
    laur.presentation.mul_mem QW (lat.1.2.2.2.comp QW.subtype) ((Nat.castAddMonoidHom ℝ).comp energy)
    wt (fun β => Nat.cast_nonneg (energy β)) hwt
    (fun c => (hfin ⌈c⌉₊).subset fun β (hβ : (energy β : ℝ) < c) =>
      Nat.cast_lt.mp (hβ.trans_le (Nat.le_ceil c))) d
    (Q₁ := (blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d).1)
    (deg₁ := (blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d).2.1)
    (wt₁ := (blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d).2.2.1)
    (blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d).2.2.2 hT'
  have h1 := h0 (by with_reducible exact hT)
  have h2 := h1 (by with_reducible exact hfin')
  obtain ⟨e, he'⟩ : ∃ e : coneBulkCompletedAlgebra data₀ ≃ₐ[ℂ] coneBulkCompletedAlgebra data,
      ∀ (β : QW) (β' : (blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d).1),
        β.val = β'.val →
        ∀ ν x, coneBulkCoefficient data β' ν (e x) = coneBulkCoefficient data₀ β ν x := by
    with_reducible exact h2
  have hb : ∀ (β : QW) ν x, coneBulkCoefficient data β ν (e x) = coneBulkCoefficient data₀ β ν x :=
    fun β ν x => he' β β rfl ν x
  exact ⟨e, hb⟩

end HodgeAtoms
