module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.even_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.evaluated_product_even
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.star_smul_left
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.named_cup_at_zero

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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice
attribute [local irreducible] blowupTargetCompletion blowupLaurent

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

/-- The evaluated product is linear over the coefficient algebra in its left factor. -/
theorem evaluatedProduct_smul_left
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
      grading 𝒜 F hFc) (c : 𝔸) (x y : 𝔸 ⊗[ℂ] Hℂ[Y]) :
    s.1.2 (c • x) y = c • s.1.2 x y := by
  obtain ⟨parityPieces, parityDecomposition, BA, hh, vv, uu', expV, cEval, hadm⟩ := s.2
  letI := parityDecomposition
  haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  obtain ⟨pair, cY, aa, hfil⟩ := admissibleSubstitution_filtered X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db hadm
  exact star_smul_left hfil c x y

set_option cleanup.letToHave false in
/-- Let `z ∂ + (∂ u) ⋆` be the pulled-back quantum connection of one summand in a bulk direction,
and let `b` commute with `z`. If `b ∂` preserves the parity decomposition and vanishes after
restriction to `Q = 0`, `θ = 0`, then `b (z ∂ + (∂ u) ⋆)` satisfies the Leibniz rule for `b ∂` on
multiples of the cohomology basis, and its matrix vanishes after this restriction. -/
theorem exists_bulk_branch_connection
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
    (hY : Y = X ∨ Y = Z)
    (s : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc)
    (z b : 𝔸) (hbz : b * z = z * b) (D : 𝔸 →ₗ[ℂ] 𝔸) (hD : D 1 = 0) :
    let Lr := blowupLaurent ℂ (r : ℤ)
    letI : CommRing Lr.1 := Lr.2.1
    letI : Algebra ℂ Lr.1 := Lr.2.2.1
    let ρ : 𝔸 → Lr.1 := masterZeroRestriction X I r hr hcodim g ω ℓX hℓX ℓXt hℓXt db
    let bY := (quantumPoincareBasis Y φ).1
    ∀ (_ : ∀ p x, x ∈ 𝒜 p → b * D x ∈ 𝒜 p)
      (_ : ∀ x, ρ (b * D x) = 0),
    ∃ T : (𝔸 ⊗[ℂ] Hℂ[Y]) →+ (𝔸 ⊗[ℂ] Hℂ[Y]),
      (∀ y, T y = b • (TensorProduct.comm ℂ 𝔸 Hℂ[Y]).symm
        ((LinearMap.lTensor Hℂ[Y] (LinearMap.mulLeft ℂ z ∘ₗ D)) (TensorProduct.comm ℂ 𝔸 Hℂ[Y] y) +
          (TensorProduct.comm ℂ Hℂ[Y] 𝔸).symm
            (s.1.2 (TensorProduct.comm ℂ Hℂ[Y] 𝔸
                ((LinearMap.lTensor Hℂ[Y] D) (∑ l, bY l ⊗ₜ[ℂ] s.1.1 l)))
              (TensorProduct.comm ℂ Hℂ[Y] 𝔸 (TensorProduct.comm ℂ 𝔸 Hℂ[Y] y))))) ∧
      (∀ (a : 𝔸) (q : Fin (L + 1)), T (a • Algebra.TensorProduct.basis 𝔸 bY q) =
        (z * (b * D a)) • Algebra.TensorProduct.basis 𝔸 bY q +
          a • T (Algebra.TensorProduct.basis 𝔸 bY q)) ∧
      ∀ p q, ρ ((Algebra.TensorProduct.basis 𝔸 bY).repr
        (T (Algebra.TensorProduct.basis 𝔸 bY q)) p) = 0 := by
  intro Lr
  let : CommRing Lr.1 := Lr.2.1
  let : Algebra ℂ Lr.1 := Lr.2.2.1
  intro ρ bY hpar hzero
  obtain ⟨T, hT, hleib, hbasis⟩ := exists_even_multiple_connection bY z b hbz D hD s.1.2
    (fun x y => evaluatedProduct_smul_left X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F s b x y) s.1.1
    (evaluatedProduct_smul_right X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F s (fun l => b * D (s.1.1 l)) fun l =>
        hpar _ _
          (substitutionCoordinate_mem_parity X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt
            db grading 𝒜 F s l))
  refine ⟨T, hT, hleib, fun p q => ?_⟩
  have hcoord : ∀ i, (Algebra.TensorProduct.basis 𝔸 bY).repr
      (∑ l, (b * D (s.1.1 l)) ⊗ₜ[ℂ] bY l) i = b * D (s.1.1 i) := fun i => by
    have hsum : ∑ l, (b * D (s.1.1 l)) ⊗ₜ[ℂ] bY l =
        ∑ l, (b * D (s.1.1 l)) • Algebra.TensorProduct.basis 𝔸 bY l :=
      Finset.sum_congr rfl fun l _ => by
        rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsum, Module.Basis.repr_sum_self]
  rw [hbasis]
  refine (evaluatedCupAtZero_masterZeroRestriction X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F hFc hY s (∑ l, (b * D (s.1.1 l)) ⊗ₜ[ℂ] bY l) q p).trans ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  exact mul_eq_zero_of_left ((congrArg ρ (hcoord i)).trans (hzero _)) _

end

end HodgeAtoms
