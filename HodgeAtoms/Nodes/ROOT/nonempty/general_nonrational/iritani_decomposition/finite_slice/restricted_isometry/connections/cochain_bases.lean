module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.quantum_poincare_basis_homogeneous

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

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


open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "Ord[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (Y).over) ℂ
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (Y).structureMap

/-- The inverse cochain comparison is componentwise on the basis and
takes a degree-two class to a vector supported on degree-two indices. -/
theorem finiteSlice_cochain_bases (Y : SmoothProjectiveComplexVariety) :
  let e : Sing[Y] ≃ₗ[ℂ] Ord[Y] :=
    DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
  (∀ x : Ord[Y], e (DFinsupp.mapRange
    (fun q a => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) q).inv.hom a)
    (fun _ => map_zero _) x) = x) ∧
  (∀ q (x : Hℂ (TopCat.of (ComplexPoint Y.over)) q),
    e (DirectSum.of _ q ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) q).inv.hom x)) =
      DirectSum.of _ q x) ∧
  ∀ {L : ℕ} (φ : Module.Basis (Fin (L+1)) ℚ (⨁ n : ℕ,
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L+1) → ℕ) (hφ : ∀ i, ∃ x, φ i = DirectSum.of _ (deg i) x)
    (x : Hℂ (TopCat.of (ComplexPoint Y.over)) 2) i,
    (quantumPoincareBasis Y φ).1.repr (e.symm (DirectSum.of _ 2 x)) i ≠ 0 →
      deg i = 2 := by
  intro e
  have he (q : ℕ) (x : Hℂ (TopCat.of (ComplexPoint Y.over)) q) :
      e.symm (DirectSum.of _ q x) = DirectSum.of _ q
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) q).inv.hom x) :=
    DFinsupp.mapRange_single (f := fun q x =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) q).inv.hom x)
      (hf := fun _ => map_zero _)
  refine ⟨fun x => e.apply_symm_apply x, fun q x => ?_, ?_⟩
  · rw [← he, e.apply_symm_apply]
  · intro L φ deg hφ x i hn
    rw [he] at hn
    exact by_contra fun h => hn (quantumPoincareBasis_repr_eq_zero_of_ne Y φ deg hφ 2 _ i h)

end HodgeAtoms
