module
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.twisted_connection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.homogeneous_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.quantum_poincare_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtered_pair.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product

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
/-- A regular quantum product carried by a substitution to an admissible parameter: the substitution
is compatible with the two products, and the connection operators at the substituted parameter are
the admissible ones and satisfy the twisted Leibniz rule. -/
theorem finiteSlice_regular_block
    (R : Type) [Ring R] [Algebra ℂ R]
    (grading : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing grading]
    [SupercommutativeAlgebra R grading]
    (𝒜 : ZMod 2 → Submodule ℂ R) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal R)
    {Y : SmoothProjectiveComplexVariety}
    {E : InvertibleSheaf Y.scheme} {hE : IsAmple Y.scheme E} {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    {hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))}
    (c : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → R)
    (u₀ : Fin (L + 1) → R)
    (star : (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]))
    (hs : finiteSliceRegularProduct R grading 𝒜 F Y φ deg hφ c u₀ star)
    (grT : ℤ × ZMod 2 → Submodule ℂ 𝕋) [GradedRing grT]
    [SupercommutativeAlgebra 𝕋 grT]
    (𝒯 : ZMod 2 → Submodule ℂ 𝕋) [GradedAlgebra 𝒯]
    (G : ℕ → Ideal 𝕋) [Nontrivial 𝕋]
    {Gc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* 𝕋}
    {hGc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt dc
      Y E hE L φ deg hφ hunit Gc}
    (q : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt dc
      grT 𝒯 G hGc)
    (σ : R →ₐ[ℂ] 𝕋) (hσ : ∀ m, ∃ n, ∀ x ∈ F n, σ x ∈ G m)
    (hc : ∀ d, σ (c (Multiplicative.ofAdd d)) =
      Gc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit d))
    (hu : ∀ i, σ (u₀ i) = q.1.1 i)
    (hp : ∀ s x, x ∈ 𝒜 s → σ x ∈ 𝒯 s)
    [TopologicalSpace 𝕋] {C : Type} [AddCommMonoid C]
    {z a : 𝕋} {Q : C → 𝕋} {b : {k : ℕ // 0 < k} → 𝕋}
    (ops : LaurentConeBulkOperators 𝕋 C dc z a Q b)
    (hpar : ∀ i x, x ∈ 𝒯 i → ops.parity x = (-1 : ℤ) ^ i.val • x)
    {Ξ : Type} (κ : Ξ → Hℂ[Y]) (χ : Ξ → C →+ ℂ) (weight : Ξ → ℂ)
    (hκ : ∀ ξ n, n ≠ 2 → (κ ξ) n = 0) :
    let basis := (quantumPoincareBasis Y φ).1
    let e := TensorProduct.comm ℂ Hℂ[Y] 𝕋
    let pull := parameterPullbackOperators 𝕋 dc ops (⇑basis) (σ ∘ u₀) q.1.2 κ χ weight
    (∀ x y, σ.toLinearMap.rTensor Hℂ[Y] (star x y) =
      q.1.2 (σ.toLinearMap.rTensor Hℂ[Y] x) (σ.toLinearMap.rTensor Hℂ[Y] y)) ∧
    (∀ (r : 𝕋) x y, q.1.2 (r • x) y = r • q.1.2 x y) ∧
    pull = parameterPullbackOperators 𝕋 dc ops (⇑basis) q.1.1 q.1.2 κ χ weight ∧
    (∀ k, ∃ T : (Hℂ[Y] ⊗[ℂ] 𝕋) →+ (Hℂ[Y] ⊗[ℂ] 𝕋), (∀ x, T x = pull.1 k x) ∧
      ∀ c x, e (T (e.symm (c • e x))) = (z * ops.bulkDerivative k c) • e x +
        (if Odd (dc k) then ops.parity c else c) • e (T x)) ∧
    (∀ ξ, ∃ T : (Hℂ[Y] ⊗[ℂ] 𝕋) →+ (Hℂ[Y] ⊗[ℂ] 𝕋), (∀ x, T x = pull.2 ξ x) ∧
      ∀ c x, e (T (e.symm (c • e x))) =
        (z * ops.curveDerivation (χ ξ) (weight ξ) c) • e x + c • e (T x)) := by
  intro basis e pull
  have hq : σ ∘ u₀ = q.1.1 := funext hu
  have hT := finiteSlice_regular_product_transport X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt
    hℓXt hiXt dc R grading 𝒜 F c u₀ star hs grT 𝒯 G q σ hσ hc (fun i _ => hu i) hp
  obtain ⟨U, dU, BA, h, v, u', expV, ev, pair, cY, red, hf, _⟩ :=
    ParameterSubstitutionData.filtered_values_with_pair X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt dc grT 𝒯 G q
  let := dU
  have : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis basis
  have hκ' : ∀ ξ i, basis.repr (κ ξ) i ≠ 0 → ((deg i : ℤ) : ZMod 2) = 0 := by
    intro ξ i hi
    have h2 : deg i = 2 := by
      by_contra h2
      exact hi (finiteSlice_repr_eq_zero_of_component basis deg
        (fun i n hn => quantumPoincareBasis_fst_degree_zero Y φ deg hφ i n hn) (κ ξ) i
        (hκ ξ _ h2))
    rw [h2]
    decide
  have hL := parameterPullbackOperators_twisted_leibniz 𝕋 hf dc ops hpar κ χ weight hκ'
  dsimp only [pull]
  rw [hq]
  exact ⟨hT.1, hT.2, rfl, hL.1, hL.2⟩

end

end HodgeAtoms
