module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler.star_smul_right_of_even_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.Topology.Separation.Sigma

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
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
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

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

/-- Each coordinate of a parameter substitution has the parity of its cohomology class. -/
theorem substitutionCoordinate_mem_parity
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
    (s : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc) (l : Fin (L + 1)) :
    s.1.1 l ∈ 𝒜 (((deg l : ℤ) : ZMod 2)) := by
  obtain ⟨parityPieces, parityDecomposition, BA, hh, vv, uu', expV, cEval, hadm⟩ := s.2
  letI := parityDecomposition
  haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  obtain ⟨pair, cY, aa, hfil⟩ := admissibleSubstitution_filtered X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db hadm
  exact HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.grading_mem_parity
    hfil _ _ _ (HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.u_mem_grading
      hfil l)

/-- The evaluated product with an even class, that is one whose coordinates have the parity of their
cohomology classes, is linear over the coefficient algebra in the other factor. -/
theorem evaluatedProduct_smul_right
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
    (s : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc) (x : Fin (L + 1) → 𝔸) (hx : ∀ l, x l ∈ 𝒜 (((deg l : ℤ) : ZMod 2)))
    (c : 𝔸) (y : 𝔸 ⊗[ℂ] Hℂ[Y]) :
    s.1.2 (∑ l, x l ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 l) (c • y) =
      c • s.1.2 (∑ l, x l ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 l) y := by
  obtain ⟨parityPieces, parityDecomposition, BA, hh, vv, uu', expV, cEval, hadm⟩ := s.2
  letI := parityDecomposition
  haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  obtain ⟨pair, cY, aa, hfil⟩ := admissibleSubstitution_filtered X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db hadm
  rw [map_sum, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => star_smul_right_of_even_total hfil l (hx l) c y

/-- A class of degree two is an even combination of the cohomology basis. -/
theorem degreeTwo_eq_sum_even
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜] (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (y : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) 2) :
    ∃ κ : Fin (L + 1) → ℂ, κ 0 = 0 ∧
      DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) 2 y =
        ∑ l, κ l • (quantumPoincareBasis Y φ).1 l ∧
      ∀ l, algebraMap ℂ 𝔸 (κ l) ∈ 𝒜 (((deg l : ℤ) : ZMod 2)) := by
  have hhom := quantumPoincareBasis_homogeneous Y φ deg hφ
  have hne := fun (i : Fin (L + 1)) (hi : deg i ≠ 2) =>
    gradedBasis_repr_of_ne (quantumPoincareBasis Y φ).1 deg hhom 2 y i hi
  refine ⟨fun l => (quantumPoincareBasis Y φ).1.repr (DirectSum.of _ 2 y) l, ?_,
    ((quantumPoincareBasis Y φ).1.sum_repr (DirectSum.of _ 2 y)).symm, fun l => ?_⟩
  · refine hne 0 ?_
    rw [homogeneousBasis_unit_degree Y φ deg hφ hunit]
    decide
  · by_cases hl : deg l = 2
    · have hdeg2 : ((deg l : ℤ) : ZMod 2) = 0 := by
        rw [hl]
        decide
      rw [hdeg2, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
    · have h0 := hne l hl
      dsimp only
      rw [h0, map_zero]
      exact Submodule.zero_mem _

end

end HodgeAtoms
