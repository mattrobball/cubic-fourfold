module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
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

/-- Quantum multiplication by the pulled-back Euler field of an admissible parameter
substitution is linear over the coefficient algebra: it is the `𝔸`-linear endomorphism
of `𝔸 ⊗[ℂ] H*(Y; ℂ)` given by the evaluated product with the pulled-back Euler field.
This is the right-linearity step for `substitution_euler_zfree_restriction`. -/
@[blueprint "substitution_euler_a_linear"]
theorem substitutionEuler_aLinear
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
      grading 𝒜 F hFc) :
    ∃ EY : 𝔸 ⊗[ℂ] Hℂ[Y] →ₗ[𝔸] 𝔸 ⊗[ℂ] Hℂ[Y],
      ∀ x, EY x = s.1.2 (TensorProduct.comm ℂ Hℂ[Y] 𝔸
        (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Y))
          (quantumPoincareBasis Y φ).1 deg s.1.1)) x := by
  set eulerA := TensorProduct.comm ℂ Hℂ[Y] 𝔸
    (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Y))
      (quantumPoincareBasis Y φ).1 deg s.1.1) with heA
  obtain ⟨parityPieces, parityDecomposition, BA, hh, vv, uu', expV, cEval, hadm⟩ := s.2
  letI := parityDecomposition
  haveI : FiniteDimensional ℂ Hℂ[Y] :=
    Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  obtain ⟨pair, cY, aa, hfil⟩ := admissibleSubstitution_filtered X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db hadm
  have hhom : ∀ j, ∃ a, (quantumPoincareBasis Y φ).1 j =
      DirectSum.of _ (deg j) a := quantumPoincareBasis_homogeneous Y φ deg hφ
  have hai : ∀ i, algebraMap ℂ 𝔸 ((quantumPoincareBasis Y φ).1.repr
      (DirectSum.of _ 2 (complexifiedTangentChernClass Y)) i) ∈
      𝒜 (((deg i : ℤ) : ZMod 2)) := by
    intro i
    by_cases hi : deg i = 2
    · have hdeg2 : ((deg i : ℤ) : ZMod 2) = 0 := by
        rw [hi]
        decide
      have h1 : (1 : 𝔸) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
      rw [hdeg2, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ h1
    · have hz : (quantumPoincareBasis Y φ).1.repr
          (DirectSum.of _ 2 (complexifiedTangentChernClass Y)) i = 0 :=
        gradedBasis_repr_of_ne _ deg hhom 2 _ i hi
      rw [hz]
      simp
  have hau : ∀ l, ((1 - (deg l : ℂ) / 2) • s.1.1 l) ∈ 𝒜 (((deg l : ℤ) : ZMod 2)) := by
    intro l
    exact Submodule.smul_mem _ _
      (HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.grading_mem_parity
        hfil _ _ _ (HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.u_mem_grading hfil l))
  have hc1exp : (1 : 𝔸) ⊗ₜ[ℂ] DirectSum.of _ 2 (complexifiedTangentChernClass Y) =
      ∑ i, (algebraMap ℂ 𝔸 ((quantumPoincareBasis Y φ).1.repr
        (DirectSum.of _ 2 (complexifiedTangentChernClass Y)) i)) ⊗ₜ[ℂ]
        (quantumPoincareBasis Y φ).1 i := by
    conv_lhs => rw [← (quantumPoincareBasis Y φ).1.sum_repr
      (DirectSum.of _ 2 (complexifiedTangentChernClass Y))]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  have heuler : eulerA = (1 : 𝔸) ⊗ₜ[ℂ] DirectSum.of _ 2 (complexifiedTangentChernClass Y) +
      ∑ l, (((1 - (deg l : ℂ) / 2) • s.1.1 l) ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 l) := by
    rw [heA, pullbackEulerField_def]
    simp only [map_add, map_sum, TensorProduct.comm_tmul]
  refine ⟨{ toFun := fun x => s.1.2 eulerA x, map_add' := ?_, map_smul' := ?_ }, fun x => rfl⟩
  · intro x y
    exact map_add _ x y
  · intro c x
    show s.1.2 eulerA (c • x) = c • s.1.2 eulerA x
    rw [heuler]
    have hT1 : s.1.2 ((1 : 𝔸) ⊗ₜ[ℂ] DirectSum.of _ 2 (complexifiedTangentChernClass Y)) (c • x)
        = c • s.1.2 ((1 : 𝔸) ⊗ₜ[ℂ] DirectSum.of _ 2 (complexifiedTangentChernClass Y)) x := by
      rw [hc1exp]
      simp only [map_sum, AddMonoidHom.finsetSum_apply]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ =>
        star_smul_right_of_even_total hfil i (hai i) c x
    have hTl : ∀ l, s.1.2 ((((1 - (deg l : ℂ) / 2) • s.1.1 l)) ⊗ₜ[ℂ]
          (quantumPoincareBasis Y φ).1 l) (c • x)
        = c • s.1.2 ((((1 - (deg l : ℂ) / 2) • s.1.1 l)) ⊗ₜ[ℂ]
          (quantumPoincareBasis Y φ).1 l) x :=
      fun l => star_smul_right_of_even_total hfil l (hau l) c x
    simp only [map_add, AddMonoidHom.add_apply, map_sum, AddMonoidHom.finsetSum_apply,
      hT1, hTl, smul_add, Finset.smul_sum]

end

end HodgeAtoms
