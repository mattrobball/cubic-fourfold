module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.assembly
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.linear_extension
public import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.Topology.Order.Separable
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.Topology.Algebra.ConstMulAction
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

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] blowupTargetCompletion blowupLaurent

/-- The evaluated product for any algebra map `σ` from the common coefficient ring: when `σ` of
`x` times a coordinate of the product of two basis vectors is `σ x` times a constant, `σ` of the
coordinate of the product with a general element is the corresponding sum. -/
theorem evaluatedProduct_of_algHom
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
    (hFc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      Y E hE L φ deg hφ hunit Fc)
    (p : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc) (v : 𝔸 ⊗[ℂ] Hℂ[Y]) (l k : Fin (L + 1))
    {S : Type} [CommRing S] [Algebra ℂ S] (σ : 𝔸 → S)
    (hσ : ∃ f : 𝔸 →ₐ[ℂ] S, ∀ y, σ y = f y) (t : Fin (L + 1) → ℂ)
    (h2 : ∀ (i : Fin (L + 1)) (x : 𝔸),
      σ (x * (Algebra.TensorProduct.basis 𝔸 (quantumPoincareBasis Y φ).1).repr
        (p.1.2 ((1 : 𝔸) ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 i)
          ((1 : 𝔸) ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 l)) k) =
      σ x * algebraMap ℂ S (t i)) :
    σ ((Algebra.TensorProduct.basis 𝔸 (quantumPoincareBasis Y φ).1).repr
        (p.1.2 v ((1 : 𝔸) ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 l)) k) =
      ∑ i, σ ((Algebra.TensorProduct.basis 𝔸 (quantumPoincareBasis Y φ).1).repr v i) *
        algebraMap ℂ S (t i) := by
  obtain ⟨f, hf⟩ := hσ
  obtain rfl : σ = f := funext hf
  exact evaluatedCupAtZero_assembly f
    (evaluatedCupAtZero_linearExtension X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc p v l k) h2

end

end HodgeAtoms
