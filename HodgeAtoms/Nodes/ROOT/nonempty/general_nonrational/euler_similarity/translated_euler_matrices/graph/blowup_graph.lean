module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
public import Mathlib.RingTheory.LaurentSeries
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import Mathlib.Algebra.BigOperators.Finprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.curve_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.laurent_scalar

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option linter.unusedSectionVars false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
section

attribute [local irreducible] degreewiseBulkCoordinateCompletion
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice blowupTargetCompletion blowupLaurent
attribute [local irreducible] coneBulkCoefficient IsNovikovImage

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

set_option cleanup.letToHave false in
/-- For the completed coefficient ring of the blowup, a positive ramification multiple gives a
substitution of Laurent series, and the pairs of an element and its Novikov image supported on
the chosen curve classes form a subalgebra, closed under coordinatewise limits, whose
coefficients vanish on deep filtration ideals. -/
theorem blowupNovikovGraph_exists
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) (𝒜 : ZMod 2 → Submodule ℂ 𝔸) (F : ℕ → Ideal 𝔸)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
      grading 𝒜 F)
    (m₀ : ℕ) (hm : 0 < m₀)
    {σ : Type} (hb : σ → {i : ℕ // 0 < i}) (hi : Function.Injective hb)
    (he : ∀ i, Even (db (hb i)))
    {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    (emb : MY →+ ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)))
    (hinj : Function.Injective emb) :
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let mon (J : σ →₀ ℕ) := J.mapDomain (fun i => (⟨hb i, he i⟩ :
      {a : {n : ℕ // 0 < n} // Even (db a)}))
    ∃ ρ : (blowupLaurent ℂ (r : ℤ)).1 →+* LaurentSeries ℂ,
      (∀ y k, (ρ y).coeff k = if (↑m₀ : ℤ) ∣ k then lc (k / ↑m₀) y else 0) ∧
      ∃ G : Subalgebra ℂ (𝔸 × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)),
        (∀ x y, (x,y) ∈ G ↔
          (∀ (c : tc.1) (J : σ →₀ ℕ), (∀ β, c.val ≠ emb β) →
            ρ (coneBulkCoefficient (d := db) tc.2.2.2 c (mon J, ∅) (toCompletion x)) = 0) ∧
            IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
              tc.2.2.2 lc m₀ emb energy hb he (toCompletion x) y) ∧
        (∀ (J : σ →₀ ℕ) (β : MY), ∃ m : ℕ, ∀ x y, (x, y) ∈ G → x ∈ F m →
          (MvPowerSeries.coeff J y).coeff β = 0) ∧
        (∀ x y, (∀ (m : ℕ) (J : σ →₀ ℕ) (β : MY), ∃ x' y', (x', y') ∈ G ∧ x - x' ∈ F m ∧
            (MvPowerSeries.coeff J y').coeff β = (MvPowerSeries.coeff J y).coeff β) →
          (x, y) ∈ G) := by
  intro tc toCompletion lc mon
  let := (blowupLaurent ℂ (r : ℤ)).2.1
  let := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let := blowupTargetCurve_hasAntidiagonal X I r hr hcodim g ω db
  obtain ⟨ρ, hρ, hρc⟩ := laurentZZeroEval_algebraMap (r : ℤ) m₀ hm
  exact ⟨ρ, hρ, novikovGraph_exists (A := 𝔸) (MY := MY) (σ := σ)
    (GS := (blowupLaurent ℂ (r : ℤ)).2.2.2.1) (QW := tc.1) (degM := tc.2.1)
    (wt := tc.2.2.1) (d := db) tc.2.2.2 toCompletion grading 𝒜 F hstruct lc m₀
    ρ hρ hρc emb hinj energy hb hi he⟩

end

end HodgeAtoms
