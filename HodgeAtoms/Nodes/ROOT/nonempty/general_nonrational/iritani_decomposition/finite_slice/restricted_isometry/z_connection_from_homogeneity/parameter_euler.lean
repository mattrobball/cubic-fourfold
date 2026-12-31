module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.Topology.Separation.Sigma

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler_a_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.bulk_branch_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.euler_side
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

/-- In an admissible presentation the scalar equations in homogeneous rows imply the
Euler column formula and the Leibniz rule for the actual grading connection. -/
theorem finiteSlice_parameter_euler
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
      grading 𝒜 F hFc)
    [TopologicalSpace 𝔸] {C : Type} [AddCommMonoid C]
    {z a : 𝔸} {Q : C → 𝔸} {b : {k : ℕ // 0 < k} → 𝔸}
    (ops : LaurentConeBulkOperators 𝔸 C db z a Q b)
    {Ξ : Type} (κ : Ξ → Hℂ[Y]) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) (ξ : Ξ)
    {K : Type} [Fintype K] [Nonempty K] (e : K → {k : ℕ // 0 < k}) (W : K → ℂ)
    (hz : ∀ t : 𝔸, z * t = t * z)
    (hκ : κ ξ = DirectSum.of _ 2 (complexifiedTangentChernClass Y))
    {M : Type} [Fintype M] (s : M → Hℂ[Y]) (q : M → ℕ)
    (hs : ∀ i, ∃ v, s i = DirectSum.of _ (q i) v) (t : M → 𝔸) (x : K → M → 𝔸)
    (ht : ∑ l, (quantumPoincareBasis Y φ).1 l ⊗ₜ[ℂ] p.1.1 l = ∑ i, s i ⊗ₜ[ℂ] t i)
    (h0 : ∀ i, ops.zEuler (t i) = 0)
    (hu : ∀ i, ops.curveDerivation (χ ξ) (w ξ) (t i) +
      ∑ α, (1 - (db (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) (t i)) =
        (1 - (q i : ℂ) / 2) • t i)
    (hx : ∀ k i, ops.zEuler (x k i) + ops.curveDerivation (χ ξ) (w ξ) (x k i) +
      ∑ α, (1 - (db (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) (x k i)) =
        ((W k - (q i : ℂ)) / 2) • x k i) :
    let H := Hℂ[Y]
    let swap := TensorProduct.comm ℂ H 𝔸
    let mul (a : 𝔸) := LinearMap.lTensor H (LinearMap.mulLeft ℂ a)
    let pull := parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Y φ).1 p.1.1 p.1.2 κ χ w
    let Z := iritaniZConnection Y φ deg 𝔸 db ops p.1.1 p.1.2
    ∃ L : H ⊗[ℂ] 𝔸 →+ H ⊗[ℂ] 𝔸,
      (∀ x, L x = Z x) ∧
      (∀ c y, swap (L (swap.symm (c • swap y))) =
        (z * ops.zEuler c) • swap y + c • swap (L y)) ∧
      ∀ k, let f := ∑ i, s i ⊗ₜ[ℂ] x k i
           Z f = mul (((W k - (TopologicalSpace.dim Y.over.left : ℂ)) / 2) • z) f - pull.2 ξ f -
             ∑ α, mul ((1 - (db (e α) : ℂ) / 2) • b (e α)) (pull.1 (e α) f) := by
  let A := 𝔸
  let u := p.1.1
  let product := p.1.2
  unfold iritaniZConnection
  with_reducible_and_instances
    have hleft := evaluatedProduct_smul_left X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX
      ℓXt hℓXt hiXt db grading 𝒜 F p
    have hbase := quantumPoincareBasis_homogeneous Y φ deg hφ
    obtain ⟨Eul, hEul⟩ := substitutionEuler_aLinear X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX
      ℓXt hℓXt hiXt db grading 𝒜 F p
    have result := finiteSlice_euler_side
      (V := fun n => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
      A db ops (TopologicalSpace.dim Y.over.left) (DirectSum.of _ 2 (complexifiedTangentChernClass Y))
      (quantumPoincareBasis Y φ).1 deg u product κ χ w ξ e W hbase hleft hz hκ s q hs t x ht h0 hu
      (fun c y => (hEul _).symm.trans ((map_smul Eul c y).trans
        (congrArg (fun v => c • v) (hEul y)))) hx
    exact result

end

end HodgeAtoms
