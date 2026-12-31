module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.filtered

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

/-- Witnesses for the regular filtered product. -/
theorem finiteSliceRegularProduct_iff
    (R : Type) [Ring R] [Algebra ℂ R]
    (grading : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing grading]
    [SupercommutativeAlgebra R grading]
    (𝒜 : ZMod 2 → Submodule ℂ R) [GradedAlgebra 𝒜] (F : ℕ → Ideal R)
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (c : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → R)
    (u₀ : Fin (L + 1) → R)
    (star : (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y])) :
    finiteSliceRegularProduct R grading 𝒜 F Y φ deg hφ c u₀ star ↔
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    letI : T2Space (ComplexPoint Y.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice
            (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let pairing := (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose
    let divisorClass (i : Fin (L + 1)) :=
      let T := TopCat.of (ComplexPoint Y.over)
      let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φ i)
      let xQ := (cochainModelComparison ℚ T 2).hom x
      let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
      let yLift := (complexCoefficients (ComplexPoint Y.over) 2).1.1 xLift
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
    ∃ (parityPieces : ZMod 2 → Submodule ℂ Hℂ[Y])
      (parityDecomposition : DirectSum.Decomposition parityPieces)
      (pairingExtension : (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]) →+ R)
      (h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ)
      (v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → R)
      (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → R)
      (expV : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → R)
      (cEval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → R)
      (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → ℂ)
      (red : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) →
        ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) → ℂ),
      letI := parityDecomposition
      haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
      Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.filteredActualQuantumCoefficientSubstitution
          grading 𝒜 parityPieces F (quantumPoincareBasis Y φ).1 0 (fun j => (deg j : ℤ))
          (quantumPoincareBasis Y φ).2.2 (quantumPoincareBasis Y φ).2.1 pairingExtension
          pair c red u₀ h v u' expV cEval star ∧
      (∀ l c, pair l c = pairing (divisorClass l.1) (Multiplicative.toAdd c).1) ∧
      (∀ i j k c P, red i j k c P =
        if ∀ t, ((deg t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd c)
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
        else 0) := by
  rfl

/-- Construct the regular product without embedding the basis into the master variables. -/
theorem finiteSlice_regular_product_exists
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (F : ℕ → Ideal A)
    (hG : IsActualConeBulkStructure data e grading 𝒜 F)
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    [FiniteDimensional ℂ Hℂ[Y]]
    (cY : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
    (hcurve : ∀ c, cY c ∈ grading (actualNovikovGrading Y.over
      (TopologicalSpace.dim Y.over.left) (Multiplicative.toAdd c), 0))
    (u : Fin (L + 1) → A)
    (hu : ∀ l, u l ∈ grading (2 - (deg l : ℤ), ((deg l : ℤ) : ZMod 2)))
    (hdiv : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2}, ∃ (h : ℂ) (v : A),
      u l.1 = algebraMap ℂ A h + v ∧ ∀ m, ∃ n₀, ∀ n ≥ n₀, v ^ n ∈ F m)
    (hterm : ∀ (i j k : Fin (L + 1)) m,
      {p : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k (Multiplicative.toAdd p.1) p.2 ≠ 0 ∧
          cY p.1 * (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
            (· ≤ ·)).map (fun l => (u l.1) ^ (p.2 l))).prod ∉ F m}.Finite) :
    ∃ star, finiteSliceRegularProduct A grading 𝒜 F Y φ deg hφ cY u star := by
  let _ : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  let _ : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let _ : T2Space (ComplexPoint Y.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice
            (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
  let _ : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
  let pairing := (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose
  let divisorClass (i : Fin (L + 1)) :=
      let T := TopCat.of (ComplexPoint Y.over)
      let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φ i)
      let xQ := (cochainModelComparison ℚ T 2).hom x
      let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
      let yLift := (complexCoefficients (ComplexPoint Y.over) 2).1.1 xLift
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
  let pair := fun (l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2})
      (c : Multiplicative (effectiveNumericalCurveClasses Y.over.hom)) =>
    pairing (divisorClass l.1) c.toAdd.1
  obtain ⟨U, dU, BA, h, v, u', expV, ev, star, hf⟩ :=
    filteredSubstitution_exists_of_actualConeBulk data e grading 𝒜 F hG Y φ deg hφ hunit
      pair cY hcurve u hu hdiv hterm
  exact ⟨star, U, dU, BA, h, v, u', expV, ev, pair, _, hf, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩

end HodgeAtoms
