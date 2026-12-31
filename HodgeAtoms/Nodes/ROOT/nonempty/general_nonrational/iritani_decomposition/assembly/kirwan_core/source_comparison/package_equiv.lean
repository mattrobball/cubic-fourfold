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

/-- Two graded completions for weights with finite sublevel sets are isomorphic with the same
coefficients, where the second one is given as a package. -/
theorem exists_equiv_of_package_eq {S₀ L : Type} [CommRing S₀] [Algebra ℂ S₀] [AddCommGroup L]
    {GS : ℤ → Submodule ℂ S₀} (hint : DirectSum.IsInternal GS) (hone : (1 : S₀) ∈ GS 0)
    (hmul : ∀ u v (x : GS u) (y : GS v), (x : S₀) * (y : S₀) ∈ GS (u + v))
    (Q : AddSubmonoid L) (degQ : Q →+ ℤ) (wt₀ wt : Q →+ ℝ) (hwt₀ : ∀ β, 0 ≤ wt₀ β)
    (hwt : ∀ β, 0 ≤ wt β) (hfin₀ : ∀ B : ℝ, {β | wt₀ β < B}.Finite) (d : {a : ℕ // 0 < a} → ℕ)
    {Q₁ : AddSubmonoid L} {deg₁ : Q₁ →+ ℤ} {wt₁ : Q₁ →+ ℝ} (data₁ : ConeBulkCompletionData ℂ S₀ GS Q₁ deg₁ wt₁ d)
    (hT : (⟨Q₁, deg₁, wt₁, data₁⟩ : Σ (Q' : AddSubmonoid L) (deg' : Q' →+ ℤ) (wt' : Q' →+ ℝ),
      ConeBulkCompletionData ℂ S₀ GS Q' deg' wt' d) =
        ⟨Q, degQ, wt, coneBulkGradedCompletion ℂ S₀ GS hint hone hmul Q degQ wt hwt d⟩)
    (hfin : ∀ B : ℝ, {β | wt₁ β < B}.Finite) :
    ∃ e : coneBulkCompletedAlgebra
        (coneBulkGradedCompletion ℂ S₀ GS hint hone hmul Q degQ wt₀ hwt₀ d) ≃ₐ[ℂ]
          coneBulkCompletedAlgebra data₁,
      ∀ (β : Q) (β' : Q₁), β.val = β'.val → ∀ ν x, coneBulkCoefficient data₁ β' ν (e x) =
        coneBulkCoefficient (coneBulkGradedCompletion ℂ S₀ GS hint hone hmul Q degQ wt₀ hwt₀ d)
          β ν x := by
  cases hT
  obtain ⟨e, he⟩ := coneBulkCompletedAlgebra_equiv_of_finite_sublevels hwt₀ hwt hfin₀ hfin
    (coneBulkGradedCompletion ℂ S₀ GS hint hone hmul Q degQ wt₀ hwt₀ d)
    (coneBulkGradedCompletion ℂ S₀ GS hint hone hmul Q degQ wt hwt d) hint hone hmul rfl rfl
  refine ⟨e, fun β β' h ν x => ?_⟩
  obtain rfl := Subtype.ext h
  exact he β ν x

end HodgeAtoms
