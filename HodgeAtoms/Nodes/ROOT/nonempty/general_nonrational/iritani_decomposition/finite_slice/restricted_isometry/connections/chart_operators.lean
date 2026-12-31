module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.curve_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.canonical_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.base_reading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.center_reading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.blowup_reading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.mirror_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.twisted_connection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.pullback_explicit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.coordinates_of_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.exists_of_scalar_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.term_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.curve_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.target_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.isBlowupTargetStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.presented_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.chart_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.transport_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.specialization_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.pullback_base_operators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.substitution_target_structure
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
attribute [local irreducible] blowupCoefficientRings Scheme.IdealSheafData.blowUp
set_option backward.defeqAttrib.useBackward true in
theorem finiteSlice_chart_operators :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩),
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (dτ : {n : ℕ // 0 < n} → ℕ),
              let degD := lat.1.2.2.2.comp D.subtype
              ∀ (wtDτ : D →+ ℝ)
                (dataτ : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtDτ dτ),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ = ⟨D, degD, wtDτ, dataτ⟩ →
              let Rτ := coneBulkCompletedAlgebra dataτ
  ∀ (g₀ : degenerationGeometry X.over I (standardProjectiveLineScalingAction S)),
    g₀ = masterDegenerationGeometryStandard g →
    let lat₀ := equivariantCurveLattice ℂ X.over I r hr codimension _ g₀
    ∀ (ℓX : Λ →+ ℝ) (hℓX : ∀ x ∈ lat₀.2.1.2.1, x ≠ 0 → 0 < ℓX x)
      (hiX : ℓX ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : lat₀.2.1.2.1, 0 ≤ f c.val})
      (ℓXt : Λ →+ ℝ) (hℓXt : ∀ x ∈ lat₀.2.1.2.2, x ≠ 0 → 0 < ℓXt x)
      (hiXt : ℓXt ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : lat₀.2.1.2.2, 0 ≤ f c.val}),
    let 𝔸 := (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr codimension _ g₀ ω
      ℓX hℓX ℓXt hℓXt dτ).2.2.2.1
    ∀ (gr : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing gr]
      [SupercommutativeAlgebra 𝔸 gr]
      (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜] (Fil : ℕ → Ideal 𝔸)
      (AZ : InvertibleSheaf cn.1.scheme) (hAZ : IsAmple cn.1.scheme AZ)
      (LZ : ℕ)
      (φZq : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
      (eZq : Fin (LZ + 1) → ℕ)
      (hφZq : ∀ i, ∃ a, φZq i = DirectSum.of _ (eZq i) a)
      (hunitZq : φZq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint cn.1.over))))
      (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
      (hdZ : ∀ i, dτ (jZ i) = eZq i)
      (τ𝔸 : TopologicalSpace 𝔸) (z𝔸 a𝔸 : 𝔸) (Q𝔸 : lat₀.2.1.1 → 𝔸)
      (b𝔸 : {k : ℕ // 0 < k} → 𝔸)
      (hpres : CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr codimension
        _ g₀ ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ hAZ LZ φZq eZq hφZq hunitZq
        dτ jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸)
      (ops : @LaurentConeBulkOperators 𝔸 _ _ τ𝔸 lat₀.2.1.1 _ dτ z𝔸 a𝔸 Q𝔸 b𝔸)
      (pZ : Fin (r - 1) → ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ))
      (m : 𝔸 = Rτ),
    IsActualConeBulkStructure dataτ (eqToIso m).toAlgEquiv gr 𝒜 Fil ∧
      ∃ (Q' : D → 𝔸) (N' : @LaurentConeBulkOperators 𝔸 _ _ τ𝔸 D _ dτ z𝔸 a𝔸 Q' b𝔸),
        LaurentConeBulkCoordinatesOn du laur D degD wtDτ dτ dataτ 𝔸 τ𝔸 z𝔸 a𝔸 Q' b𝔸 ∧
        ops.parity = N'.parity ∧ ops.bulkDerivative = N'.bulkDerivative ∧
        ∀ (χ : Λ →+ ℂ) w, ops.curveDerivation (χ.comp lat₀.2.1.1.subtype) w =
          N'.curveDerivation (χ.comp D.subtype) w := by
  intro X I _ _ r hr codimension g NX Λ lat D du laur Xt cn ω dτ degD wtDτ dataτ hdataτ Rτ
  intro g₀ hg₀ lat₀ ℓX hℓX hiX ℓXt hℓXt hiXt 𝔸 gr _ _ 𝒜 _ Fil
    AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops𝔸 pZ m
  let _ : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  let _ : TopologicalSpace 𝔸 := τ𝔸
  have hc := finiteSlice_presented_coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
    cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ hAZ LZ φZq eZq hφZq hunitZq dτ jZ hjZ hdZ
    ℓX hℓX ℓXt hℓXt τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres
  have ht := parameterSubstitution_targetStructure X cn.1 I cn.2.1 r hr codimension g₀ ω
    cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ (pZ ⟨0, by omega⟩)
  have ha := isBlowupTargetStructure_isActualConeBulkStructure ℂ X.over I r hr codimension _
    g₀ ω ℓX hℓX ℓXt hℓXt dτ gr 𝒜 Fil _ ht
  have hm := blowupTargetCompletion_eq ℂ X.over I r hr codimension _ g₀ ω ℓX hℓX ℓXt hℓXt dτ
  have hpack := (blowupTargetCompletion_independent X I r hr codimension g₀ g ω dτ).trans hdataτ
  have hand := finiteSlice_transport_operators (Λ := Λ) (du := du) laur (d := dτ)
    _ _ hpack 𝔸 hm m gr 𝒜 Fil ha τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hc ops𝔸
  exact hand

end HodgeAtoms
