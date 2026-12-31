module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import TauCeti.AlgebraicTopology.Singular.Additivity

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry
open HodgeAtoms.TwistInvariance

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
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I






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


local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

/-- The components of `dec` on the cohomology of the varieties of `iritani_decomposition`:
`H^*(X;ℚ) → H^*(X̃;ℚ)`, `α ↦ φ^*α`, and for each `j < r - 1` the map `H^*(Z;ℚ) → H^*(X̃;ℚ)`,
`β ↦ j_*(p^j ∪ π^*β)` (through the identification `eZ` of `Z` with the center), i.e.
`blowupDecompositionMap` restricted to the summands. -/
noncomputable def blowupDecompositionComponents
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n) :
    ((⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)) →ₗ[ℚ]
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) k : Type))) ×
    (Fin (r - 1) →
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)) →ₗ[ℚ]
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) k : Type))) :=
  let HXt := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) k : Type)
  let HX := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)
  let HZ := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)
  let ZO : Over Base := Over.mk (I.subschemeι ≫ X.over.hom)
  let ezTop : TopCat.of (ComplexPoint ZO) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap eZ.inv)
  let toZO : HZ →ₗ[ℚ] ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint ZO)) k : Type) :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k ezTop)
  let BO : Over Base := Over.mk (I.blowUpπ ≫ X.over.hom)
  let blTop : TopCat.of (ComplexPoint (X̃).over) ⟶ TopCat.of (ComplexPoint BO) :=
    TopCat.ofHom (Point.continuousMap (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)))
  let toXt : (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint BO)) k : Type)) →ₗ[ℚ] HXt :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k blTop)
  let comps := @blowupDecompositionMapComponents _ X.over.hom n r hn _ I hnZ hr hrn
  let decX : HX →ₗ[ℚ] HXt := toXt ∘ₗ comps.1
  let decZ (j : Fin (r - 1)) : HZ →ₗ[ℚ] HXt := toXt ∘ₗ comps.2 j ∘ₗ toZO
  (decX, decZ)


end

end HodgeAtoms
