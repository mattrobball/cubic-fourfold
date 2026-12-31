module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution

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

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

set_option cleanup.letToHave false in
/-- Unpacking `ParameterSubstitutionData` with the explicit numerical divisor pairing,
curve monomial coefficients, and reduced correlator coefficients. -/
theorem ParameterSubstitutionData.filtered_values_with_pair
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    {Y : SmoothProjectiveComplexVariety}
    {E : InvertibleSheaf Y.scheme} {hE : IsAmple Y.scheme E} {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    {hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))}
    {Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* 𝔸}
    {hFc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      Y E hE L φ deg hφ hunit Fc}
    (p : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc) :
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
      (pairingExtension : (𝔸 ⊗[ℂ] Hℂ[Y]) →+ (𝔸 ⊗[ℂ] Hℂ[Y]) →+ 𝔸)
      (h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ)
      (v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → 𝔸)
      (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → 𝔸)
      (expV : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → 𝔸)
      (cEval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → 𝔸)
      (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → ℂ)
      (cY : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → 𝔸)
      (red : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) →
        ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) → ℂ),
      letI := parityDecomposition
      haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
      Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.filteredActualQuantumCoefficientSubstitution
          grading 𝒜 parityPieces F (quantumPoincareBasis Y φ).1 0 (fun j => (deg j : ℤ))
          (quantumPoincareBasis Y φ).2.2 (quantumPoincareBasis Y φ).2.1 pairingExtension
          pair cY red p.1.1 h v u' expV cEval p.1.2 ∧
      (∀ l c, pair l c = pairing (divisorClass l.1) (Multiplicative.toAdd c).1) ∧
      (∀ c, cY c = Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit
        (Multiplicative.toAdd c))) ∧
      (∀ i j k c P, red i j k c P =
        if ∀ t, ((deg t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd c)
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
        else 0) := by
  intro pairing divisorClass
  obtain ⟨parityPieces, parityDecomposition, pairingExtension, h, v, u', expV, cEval, hadm⟩ :=
    p.2
  let := parityDecomposition
  have : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  rw [admissibleSubstitution.eq_def] at hadm
  obtain ⟨-, hfil⟩ := hadm
  refine ⟨parityPieces, parityDecomposition, pairingExtension, h, v, u', expV, cEval,
    _, _, _, hfil, ?_, ?_, ?_⟩
  · intro l c
    rfl
  · intro c
    rfl
  · intro i j k c P
    rfl

end

end HodgeAtoms
