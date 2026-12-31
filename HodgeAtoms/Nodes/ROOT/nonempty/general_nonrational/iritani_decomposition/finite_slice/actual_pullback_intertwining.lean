module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining_along

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback

/-- Intertwining of the actual pulled-back quantum connections by the base rows `ψB` and the
center rows `ψC` of a substituted comparison matrix over the finite-slice algebra `Rτ`.

All three connections are taken over the graded completion `𝔸` of `blowupCoefficientRings` for
the standard model `g₀ = masterDegenerationGeometryStandard g` and the bulk degrees `dτ`: they are
the `X̃`, `X` and center components of `admissibleParameterPullback` in the bulk and divisor
directions, and `iritaniZConnection` in the direction `z∂_z`. They are taken at admissible
parameters `pXt`, `pX`, `pZ j` whose vectors are the `τ̃` point `∑_α basisT α ⊗ b_{τIndex α}`,
the base point `∑_i basisX i ⊗ tX i` and the center points `∑_i basisZ i ⊗ tZ j i` (`basisT`,
`basisX`, `basisZ` are the classes `bXt`, `bX`, `bZ` read in the cohomology model of the quantum
product by `cochainModelComparison`). The elements `tX i`, `tZ j i` of `Rτ` and the rows
`ψB`, `ψC` are read on `𝔸` through a continuous algebra equivalence `ε : 𝔸 ≃ₐ Rτ` matching `z`,
`a`, the curve and bulk coordinates and the coefficient operators (the divisor weights on the
`Rτ` side are `divisorChild4Weights`, restricted to the curve monoid of `g`).

The predicate says that for all these data the three operator families satisfy
`finiteSlicePullbackIntertwining` with the rows `ψB`, `ψC`: `∇ (Ψ_H s) = Ψ_H (∇ s)` in every
finite-slice bulk direction, every divisor direction `ξ ∈ H_T²(W)` and the direction `z∂_z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining"]
noncomputable def finiteSliceActualPullbackIntertwining
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    {K : Type} [Fintype K]
    (τIndex : K ↪ {n : ℕ // 0 < n}) (dτ : {n : ℕ // 0 < n} → ℕ)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (bXt : K → OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
    (Rτ : AlgCat.{0} ℂ) [TopologicalSpace Rτ]
    (zτ aτ : Rτ) (Qτ : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → Rτ)
    (bτ : {k : ℕ // 0 < k} → Rτ)
    (opsτ : LaurentConeBulkOperators Rτ
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 dτ zτ aτ Qτ bτ)
    (ψB : (Σ q, ιX q) → K → Rτ) (ψC : Fin (r - 1) → (Σ q, ιZ q) → K → Rτ)
    (tX : (Σ q, ιX q) → Rτ) (tZ : Fin (r - 1) → (Σ q, ιZ q) → Rτ) : Prop :=
  finiteSliceActualPullbackIntertwiningAlong (Index := fun A B => A ≃ₐ[ℂ] B) (fun _ _ ε => ε)
    X I r hr codimension g h bX bZ τIndex dτ ω bXt Rτ zτ aτ Qτ bτ opsτ ψB ψC tX tZ

end

end HodgeAtoms
