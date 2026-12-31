module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal_blocks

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
  (dc : {a : ℕ // 0 < a} → ℕ)

local notation "𝕋" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt dc).2.2.2.1


set_option cleanup.letToHave false in
/-- Two regular quantum products over a master ring, carried by a substitution to admissible
parameters of a canonical chart, and a matrix whose columns satisfy the connection equations over the
master ring: the matrix is horizontal for the two pullback connections in the chart. -/
theorem finiteSlice_horizontal_of_regular
    (R : AlgCat.{0} ℂ)
    (grading : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing grading]
    [SupercommutativeAlgebra R grading]
    (𝒜 : ZMod 2 → Submodule ℂ R) [GradedAlgebra 𝒜] (F : ℕ → Ideal R)
    (grT : ℤ × ZMod 2 → Submodule ℂ 𝕋) [GradedRing grT] [SupercommutativeAlgebra 𝕋 grT]
    (𝒯 : ZMod 2 → Submodule ℂ 𝕋) [GradedAlgebra 𝒯] (G : ℕ → Ideal 𝕋) [Nontrivial 𝕋]
    (σ : R →ₐ[ℂ] 𝕋) (hσ : ∀ m, ∃ n, ∀ x ∈ F n, σ x ∈ G m)
    (hp : ∀ s x, x ∈ 𝒜 s → σ x ∈ 𝒯 s)
    [TopologicalSpace 𝕋] {C : Type} [AddCommMonoid C]
    {zB a : 𝕋} {Q : C → 𝕋} {b : {k : ℕ // 0 < k} → 𝕋}
    (ops : LaurentConeBulkOperators 𝕋 C dc zB a Q b)
    (hpar : ∀ i x, x ∈ 𝒯 i → ops.parity x = (-1 : ℤ) ^ i.val • x)
    {Ξ : Type} (χ : Ξ → C →+ ℂ) (weight : Ξ → ℂ)
    (z : R) (hz : σ z = zB)
    {J : Type} (S : Finset J) (E : J → R →ₗ[ℂ] R) (D : Ξ → R →ₗ[ℂ] R)
    {K M : Type} [Fintype K] [Fintype M] (τ : K → {n : ℕ // 0 < n})
    (hB : ∀ k, ∃ w : J → 𝕋, (∀ i ∈ S, zB * w i = w i * zB) ∧
      ∀ x, ops.bulkDerivative (τ k) (σ x) = ∑ j ∈ S, w j * σ (E j x))
    (hD : ∀ ξ, ∃ w : J → 𝕋, (∀ i ∈ S, zB * w i = w i * zB) ∧
      ∀ x, ops.curveDerivation (χ ξ) (weight ξ) (σ x) =
        σ (D ξ x) + ∑ j ∈ S, w j * σ (E j x))
    {Y₁ Y₂ : SmoothProjectiveComplexVariety}
    {E₁ : InvertibleSheaf Y₁.scheme} {hE₁ : IsAmple Y₁.scheme E₁} {L₁ : ℕ}
    {φ₁ : Module.Basis (Fin (L₁ + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y₁.over)) n)}
    {deg₁ : Fin (L₁ + 1) → ℕ} {hφ₁ : ∀ j, ∃ a, φ₁ j = DirectSum.of _ (deg₁ j) a}
    {hunit₁ : φ₁ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y₁.over)))}
    {Gc₁ : actualZBulkSeriesRing Y₁ E₁ hE₁ L₁ φ₁ deg₁ hφ₁ hunit₁ →+* 𝕋}
    {hGc₁ : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt dc
      Y₁ E₁ hE₁ L₁ φ₁ deg₁ hφ₁ hunit₁ Gc₁}
    (q₁ : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt dc
      grT 𝒯 G hGc₁)
    {c₁ : Multiplicative (effectiveNumericalCurveClasses Y₁.over.hom) → R}
    {u₁ : Fin (L₁ + 1) → R}
    {m₁ : (R ⊗[ℂ] Hℂ[Y₁]) →+ (R ⊗[ℂ] Hℂ[Y₁]) →+ (R ⊗[ℂ] Hℂ[Y₁])}
    (hs₁ : finiteSliceRegularProduct R grading 𝒜 F Y₁ φ₁ deg₁ hφ₁ c₁ u₁ m₁)
    (hc₁ : ∀ d, σ (c₁ (Multiplicative.ofAdd d)) =
      Gc₁ (actualZBulkCurveMonomial Y₁ E₁ hE₁ L₁ φ₁ deg₁ hφ₁ hunit₁ d))
    (hu₁ : ∀ i, σ (u₁ i) = q₁.1.1 i)
    {κ₁ : Ξ → Hℂ[Y₁]}
    {p₁ : ({k : ℕ // 0 < k} → Hℂ[Y₁] ⊗[ℂ] 𝕋 → Hℂ[Y₁] ⊗[ℂ] 𝕋) ×
      (Ξ → Hℂ[Y₁] ⊗[ℂ] 𝕋 → Hℂ[Y₁] ⊗[ℂ] 𝕋)}
    (h₁ : p₁ = parameterPullbackOperators 𝕋 dc ops (quantumPoincareBasis Y₁ φ₁).1
      q₁.1.1 q₁.1.2 κ₁ χ weight)
    (hκ₁ : ∀ ξ n, n ≠ 2 → (κ₁ ξ) n = 0)
    {E₂ : InvertibleSheaf Y₂.scheme} {hE₂ : IsAmple Y₂.scheme E₂} {L₂ : ℕ}
    {φ₂ : Module.Basis (Fin (L₂ + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y₂.over)) n)}
    {deg₂ : Fin (L₂ + 1) → ℕ} {hφ₂ : ∀ j, ∃ a, φ₂ j = DirectSum.of _ (deg₂ j) a}
    {hunit₂ : φ₂ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y₂.over)))}
    {Gc₂ : actualZBulkSeriesRing Y₂ E₂ hE₂ L₂ φ₂ deg₂ hφ₂ hunit₂ →+* 𝕋}
    {hGc₂ : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt dc
      Y₂ E₂ hE₂ L₂ φ₂ deg₂ hφ₂ hunit₂ Gc₂}
    (q₂ : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt dc
      grT 𝒯 G hGc₂)
    {c₂ : Multiplicative (effectiveNumericalCurveClasses Y₂.over.hom) → R}
    {u₂ : Fin (L₂ + 1) → R}
    {m₂ : (R ⊗[ℂ] Hℂ[Y₂]) →+ (R ⊗[ℂ] Hℂ[Y₂]) →+ (R ⊗[ℂ] Hℂ[Y₂])}
    (hs₂ : finiteSliceRegularProduct R grading 𝒜 F Y₂ φ₂ deg₂ hφ₂ c₂ u₂ m₂)
    (hc₂ : ∀ d, σ (c₂ (Multiplicative.ofAdd d)) =
      Gc₂ (actualZBulkCurveMonomial Y₂ E₂ hE₂ L₂ φ₂ deg₂ hφ₂ hunit₂ d))
    (hu₂ : ∀ i, σ (u₂ i) = q₂.1.1 i)
    {κ₂ : Ξ → Hℂ[Y₂]}
    {p₂ : ({k : ℕ // 0 < k} → Hℂ[Y₂] ⊗[ℂ] 𝕋 → Hℂ[Y₂] ⊗[ℂ] 𝕋) ×
      (Ξ → Hℂ[Y₂] ⊗[ℂ] 𝕋 → Hℂ[Y₂] ⊗[ℂ] 𝕋)}
    (h₂ : p₂ = parameterPullbackOperators 𝕋 dc ops (quantumPoincareBasis Y₂ φ₂).1
      q₂.1.1 q₂.1.2 κ₂ χ weight)
    (hκ₂ : ∀ ξ n, n ≠ 2 → (κ₂ ξ) n = 0)
    (bT : Module.Basis K ℂ Hℂ[Y₁]) (basisT : K → Hℂ[Y₁]) (hbT : ∀ k, bT k = basisT k)
    (v : M → Hℂ[Y₂]) (ψ : M → K → R)
    (hcD : ∀ ξ k, ∃ s : K → R,
      ((LinearMap.mulLeft ℂ z) ∘ₗ D ξ).rTensor Hℂ[Y₁] (1 ⊗ₜ[ℂ] basisT k) +
        m₁ ((1 : R) ⊗ₜ[ℂ] κ₁ ξ + (D ξ).rTensor Hℂ[Y₁]
          (∑ i, u₁ i ⊗ₜ[ℂ] (quantumPoincareBasis Y₁ φ₁).1 i)) (1 ⊗ₜ[ℂ] basisT k) =
          ∑ k', s k' ⊗ₜ[ℂ] basisT k' ∧
      ((LinearMap.mulLeft ℂ z) ∘ₗ D ξ).rTensor Hℂ[Y₂] (∑ i, ψ i k ⊗ₜ[ℂ] v i) +
        m₂ ((1 : R) ⊗ₜ[ℂ] κ₂ ξ + (D ξ).rTensor Hℂ[Y₂]
          (∑ i, u₂ i ⊗ₜ[ℂ] (quantumPoincareBasis Y₂ φ₂).1 i)) (∑ i, ψ i k ⊗ₜ[ℂ] v i) =
          ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i)
    (hcB : ∀ j k, ∃ s : K → R,
      ((LinearMap.mulLeft ℂ z) ∘ₗ E j).rTensor Hℂ[Y₁] (1 ⊗ₜ[ℂ] basisT k) +
        m₁ ((1 : R) ⊗ₜ[ℂ] 0 + (E j).rTensor Hℂ[Y₁]
          (∑ i, u₁ i ⊗ₜ[ℂ] (quantumPoincareBasis Y₁ φ₁).1 i)) (1 ⊗ₜ[ℂ] basisT k) =
          ∑ k', s k' ⊗ₜ[ℂ] basisT k' ∧
      ((LinearMap.mulLeft ℂ z) ∘ₗ E j).rTensor Hℂ[Y₂] (∑ i, ψ i k ⊗ₜ[ℂ] v i) +
        m₂ ((1 : R) ⊗ₜ[ℂ] 0 + (E j).rTensor Hℂ[Y₂]
          (∑ i, u₂ i ⊗ₜ[ℂ] (quantumPoincareBasis Y₂ φ₂).1 i)) (∑ i, ψ i k ⊗ₜ[ℂ] v i) =
          ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i)
    (ψ' : M → K → 𝕋) (hψ : ∀ i k, ψ' i k = σ (ψ i k)) :
    finiteSliceHorizontal basisT v ψ' (fun α => p₁.1 (τ α)) (fun α => p₂.1 (τ α)) p₁.2 p₂.2 := by
  have e : ψ' = fun i k => σ (ψ i k) := funext fun i => funext fun k => hψ i k
  subst e
  have hb₁ :=
    finiteSlice_regular_block X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt dc R grading
      𝒜 F c₁ u₁ m₁ hs₁ grT 𝒯 G q₁ σ hσ hc₁ hu₁ hp ops hpar κ₁ χ weight hκ₁
  have hb₂ :=
    finiteSlice_regular_block X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt dc R grading
      𝒜 F c₂ u₂ m₂ hs₂ grT 𝒯 G q₂ σ hσ hc₂ hu₂ hp ops hpar κ₂ χ weight hκ₂
  exact finiteSlice_horizontal_of_blocks R 𝕋 σ dc z hz ops χ weight S E D τ hB hD
    _ u₁ κ₁ m₁ _ _ u₂ κ₂ m₂ _ p₁ ⟨hb₁.1, hb₁.2.1, hb₁.2.2.1.trans h₁.symm, hb₁.2.2.2⟩
    p₂ ⟨hb₂.1, hb₂.2.1, hb₂.2.2.1.trans h₂.symm, hb₂.2.2.2⟩ bT basisT hbT v ψ hcD hcB

end

end HodgeAtoms
