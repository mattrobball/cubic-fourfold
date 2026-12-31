module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.filtered_values.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.right_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.child3.right_unit_base_constant_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms


open BlowupCoefficientRings CurveEnergyAndConeFiltrations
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
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [integralCenter : IsIntegral I.subscheme] [smoothCenter : Smooth (I.subschemeι ≫ X.over.hom)]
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

variable
    (grading : ℤ × ZMod 2 → Submodule ℂ (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1) [gradedRing : GradedRing grading]
    [supercommutative : SupercommutativeAlgebra (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1 grading]
    (𝒜 : ZMod 2 → Submodule ℂ (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1) [gradedAlgebra : GradedAlgebra 𝒜]
    (F : ℕ → Ideal (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)

set_option cleanup.letToHave false in
/-- The evaluated quantum product of an admissible parameter substitution has
the basis unit as a right unit: multiplying any element on the right by
`1 ⊗ e₀` returns it. -/
theorem parameterSubstitutionData_star_unit
    {Y : SmoothProjectiveComplexVariety} {E : InvertibleSheaf Y.scheme}
    {hE : IsAmple Y.scheme E} {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    {hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))}
    {Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* 𝔸}
    {hFc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      Y E hE L φ deg hφ hunit Fc}
    (data : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc)
    (v : 𝔸 ⊗[ℂ] Hℂ[Y]) :
    data.1.2 v (1 ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 0) = v := by
  classical
  obtain ⟨parityPieces, parityDecomposition, pairingExtension, h, vv, u', expV, cEval,
      pair0, cY0, a0, hfil, hpair0, hcY, ha0⟩ :=
    ParameterSubstitutionData.filtered_values X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX
      ℓXt hℓXt hiXt db grading 𝒜 F data
  letI := parityDecomposition
  haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  -- The bulk correlator coefficient with the unit in the second slot.
  have hcoeff : ∀ (i k : Fin (L + 1)) (d : effectiveNumericalCurveClasses Y.over.hom)
      (J : Fin (L + 1) → ℕ) (hJ : ∀ j, (deg j : ZMod 2) = 1 → J j ≤ 1),
      bulkCorrelatorCoefficient Y (⇑φ) deg hφ i 0 k d J =
        if J = 0 ∧ d = 0 then
          (quantumPoincareBasis Y φ).2.2 ((quantumPoincareBasis Y φ).1 i)
            ((quantumPoincareBasis Y φ).1 k)
        else 0 := by
    intro i k d J hJ
    have hK : ∀ j, (deg j : ZMod 2) = 1 → (Finsupp.equivFunOnFinite.symm J) j ≤ 1 := by
      intro j hj
      simpa using hJ j hj
    have h1 := bulkCorrelatorSeries_coefficient Y E hE L φ deg hφ hunit i 0 k
      ((deg i : ℤ) + deg 0 + deg k - 2 * (TopologicalSpace.dim Y.over.left : ℤ))
      ⟨Finsupp.equivFunOnFinite.symm J, hK⟩ d
    rw [bulkCorrelatorSeries_rightUnit_coeff, if_pos rfl] at h1
    have h2 : bulkCorrelatorCoefficient Y (⇑φ) deg hφ i 0 k d J =
        bulkCoefficient (fun t => (deg t : ℤ))
          (fun m ℓ => numericalPrimaryCorrelator Y (3 + m) d
            (fun t => bulkCorrelatorInsertion Y (fun s => φ s) (Fin.append ![i, 0, k] ℓ t)))
          (fun (m : ℕ) (ℓ : Fin m → Fin (L + 1)) => ((-1 : ℤˣ) ^ (∑ t : Fin m, deg (ℓ t) *
          (deg i + deg 0 + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u))))) J := by
      show bulkCoefficient (fun t => (deg t : ℤ))
        (fun m ℓ => numericalPrimaryCorrelator Y (3 + m) d
          (Fin.append ![bulkCorrelatorInsertion Y (fun s => φ s) i,
            bulkCorrelatorInsertion Y (fun s => φ s) 0,
            bulkCorrelatorInsertion Y (fun s => φ s) k]
            (fun x => bulkCorrelatorInsertion Y (fun s => φ s) (ℓ x))))
        (fun (m : ℕ) (ℓ : Fin m → Fin (L + 1)) => ((-1 : ℤˣ) ^ (∑ t : Fin m, deg (ℓ t) *
        (deg i + deg 0 + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u))))) J = _
      congr 1
      funext m ℓ
      congr 1
      funext t
      induction t using Fin.addCases with
      | left a =>
        simp only [Fin.append_left]
        fin_cases a <;> rfl
      | right a =>
        simp only [Fin.append_right]
    have hJ' : ((Finsupp.equivFunOnFinite.symm J : Fin (L + 1) →₀ ℕ) : Fin (L + 1) → ℕ) = J :=
      Finsupp.coe_equivFunOnFinite_symm J
    have hJ0 : (Finsupp.equivFunOnFinite.symm J : Fin (L + 1) →₀ ℕ) = 0 ↔ J = 0 := by
      rw [← Finsupp.coe_eq_zero, hJ']
    simp only [hJ', hJ0, true_and] at h1
    rw [h2]
    exact h1.symm
  -- Vanishing of the reduced coefficient with a unit in the second slot,
  -- away from the constant term.
  have ha0_ne : ∀ (i k : Fin (L + 1))
      (c : Multiplicative (effectiveNumericalCurveClasses Y.over.hom))
      (P : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ),
      (c, P) ≠ (1, 0) → a0 i 0 k c P = 0 := by
    intro i k c P hp
    rw [ha0]
    by_cases hcond : ∀ t, ((deg t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1
    · have hJ : ∀ j, (deg j : ZMod 2) = 1 →
          (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0) j ≤ 1 := by
        intro j hj
        by_cases ht : j ≠ 0 ∧ (deg j : ℤ) ≠ 2
        · simp only [dif_pos ht]
          exact hcond ⟨j, ht⟩ hj
        · simp only [dif_neg ht]
          exact Nat.zero_le 1
      rw [if_pos hcond, hcoeff i k _ _ hJ, if_neg]
      rintro ⟨hJ0, hc0⟩
      apply hp
      refine Prod.ext ?_ (funext fun t => ?_)
      · show c = 1
        rw [← ofAdd_toAdd c, hc0, ofAdd_zero]
      · have := congrFun hJ0 t.1
        simpa only [dif_pos t.2, Pi.zero_apply] using this
    · rw [if_neg hcond]
  -- The constant term of the reduced coefficient with a unit in the second slot.
  have ha00 : ∀ i k : Fin (L + 1),
      a0 i 0 k 1 0 = (quantumPoincareBasis Y φ).2.2 ((quantumPoincareBasis Y φ).1 i)
        ((quantumPoincareBasis Y φ).1 k) := by
    intro i k
    have hI0 : (fun t : Fin (L + 1) =>
        if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then
          (0 : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) ⟨t, ht⟩ else 0) = 0 := by
      funext t
      by_cases ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 <;> simp [ht]
    rw [ha0]
    split_ifs with hcond
    · rw [hI0, hcoeff i k _ 0 (fun _ _ => Nat.zero_le 1), if_pos ⟨rfl, toAdd_one⟩]
    · exact absurd (fun t _ => Nat.zero_le 1) hcond
  -- The curve coefficient of the zero class is one.
  have hcY0 : cY0 1 = 1 := by
    rw [hcY, toAdd_one]
    have hmono : actualZBulkCurveMonomial Y E hE L φ deg hφ hunit 0 = 1 :=
      actualZBulkCurveMonomial_zero Y E hE L φ deg hφ hunit
    rw [hmono, map_one]
  exact Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.star_right_unit
    hfil hpair0 hcY0 ha0_ne ha00 v

end

end HodgeAtoms
