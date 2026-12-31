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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.chart_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.mirror_support_of_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.chart_chain_from_generators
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
/-- The filtered substitution along the inverse mirror map between the source
chart and a presented chart, in the coordinates of the presented chart. -/
theorem finiteSlice_transfer_apply :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))],
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    letI : AlgebraicGeometry.IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let Ct := lat.2.1.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let sub := blowupSubstitutionCoordinates NX s
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    let toCenter : HZ →ₐ[ℂ] HC := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HC := toCenter (DirectSum.of _ i.1 (bZ i.1 i.2))
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    ∀ (columnDegree : K → ℕ) (column : K → H),
      (∀ i : IX, columnDegree (.inl i) = i.1) →
      (∀ (j : Fin (r - 1)) (i : IZ), columnDegree (.inr ⟨i.1, (j, i.2)⟩) = 2 * j.val + i.1 + 2) →
      (∀ i : IX, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
      (∀ (j : Fin (r - 1)) (i : IZ), column (.inr ⟨i.1, (j, i.2)⟩) =
        DirectSum.of _ (2 * j.val + i.1 + 2) (c.2.1 i.1 j i.2)) →
    let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (bXt : Module.Basis K ℂ HT),
          (∀ i, bXt i = DirectSum.of _ (columnDegree i)
            (ConcreteCategory.hom (kirwanMapXTilde h (columnDegree i))
              ((column i) (columnDegree i)))) →
          ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
            (enum : {n : ℕ // 0 < n} ≃ J)
            (τIndex : K ↪ {n : ℕ // 0 < n}),
            StrictMono τIndex →
            ∀ (dτ : {n : ℕ // 0 < n} → ℕ), (∀ i, dτ (τIndex i) = columnDegree i) →
              let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
              let degD := lat.1.2.2.2.comp D.subtype
              ∀ (wtD : D →+ ℝ)
                (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d = ⟨D, degD, wtD, data⟩ →
              ∀ (wtDτ : D →+ ℝ)
                (dataτ : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtDτ dτ),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ = ⟨D, degD, wtDτ, dataτ⟩ →
              let R := coneBulkCompletedAlgebra data
              let Rτ := coneBulkCompletedAlgebra dataτ
              let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
              let energy := masterEffectiveEnergy X.over I r hr codimension g
                (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
              let VSeries := TauCeti.NovikovSeries
                (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
                D energy
              let mirror := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b one degree hb1 hbdeg P hP bXt ω
              let T := mirror.1
              let generator (i : K) : VSeries :=
                TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X parity
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
              ∀ (V : K → VSeries),
                (∀ i k, (((V i).coeff 0).coeff 0).coeff k = 0) →
                (∀ i, NovikovSuperSubstitution parity energy V (T i) (generator i)) →
                (∀ i, NovikovSuperSubstitution parity energy T (V i) (generator i)) →
                    let coords := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ
                      hUnitX hUnitZ N b
                    let sourceGenerators := laurentConeBulkGenerators du laur D degD wtD d data
                    let targetGenerators := laurentConeBulkGenerators du laur D degD wtDτ dτ dataτ
                    let EvenIndexτ := {n : {n : ℕ // 0 < n} // Even (dτ n)}
                    let OddIndexτ := {n : {n : ℕ // 0 < n} // Odd (dτ n)}
                    let Bulkτ := (EvenIndexτ →₀ ℕ) × Finset OddIndexτ
                    -- the degree of a monomial in the coordinates `b_n` of degree `2 - dτ n`
                    let weightτ (ν : Bulkτ) : ℤ :=
                      ν.1.sum (fun n m => (m : ℤ) * (2 - (dτ n.val : ℤ))) +
                        ∑ n ∈ ν.2, (2 - (dτ n.val : ℤ))
                    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
                      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
                    -- `y` has the coefficients of the series `u` (no `z`, exponents scaled by `stride`)
                    let hasSeries (u : VSeries) (y : Rτ) : Prop :=
                      ∀ (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
                        (∀ j, Odd (columnDegree j) → n j ≤ 1) →
                        let n' := Finsupp.mapDomain τIndex n
                        coeffτ y β
                            (n'.subtypeDomain (fun j => Even (dτ j)),
                              n'.support.subtype (fun j => Odd (dτ j))) z k =
                          if z = 0 ∧ stride ∣ k then
                            ((u.coeff β).coeff n).coeff (k / stride) else 0
                    ∀ (v : K → {x : Rτ // x ∈ Aτ}) (σ : R →ₐ[ℂ] Rτ),
                      (∀ i, hasSeries (V i) (v i).val) →
                      (∀ x, σ (laurentConeBulkScalar du laur D degD wtD d data x) =
                        laurentConeBulkScalar du laur D degD wtDτ dτ dataτ x) →
                      (∀ β : D, σ (sourceGenerators.2.2.1 β) = targetGenerators.2.2.1 β) →
                      (∀ a, σ (sourceGenerators.2.2.2 a) =
                        ∑ i : K, coords i (enum a) • (v i).val) →
                      (∀ n, ∃ m, ∀ x : R,
                        ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
                    ∀ (gr₀ : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr₀]
                      [SupercommutativeAlgebra R gr₀] (U₀ : ZMod 2 → Submodule ℂ R)
                      [GradedAlgebra U₀] (F₀ : ℕ → Ideal R),
                      IsActualConeBulkStructure data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr₀ U₀ F₀ →
                    ∀ [topR : TopologicalSpace R]
                      (opsR : LaurentConeBulkOperators R D d sourceGenerators.1
                        sourceGenerators.2.1 sourceGenerators.2.2.1 sourceGenerators.2.2.2),
                      LaurentConeBulkCoordinatesOn du laur D degD wtD d data R topR
                        sourceGenerators.1 sourceGenerators.2.1 sourceGenerators.2.2.1
                        sourceGenerators.2.2.2 →
                    ∀ [topRτ : TopologicalSpace Rτ]
                      (opsτ : LaurentConeBulkOperators Rτ D dτ targetGenerators.1
                        targetGenerators.2.1 targetGenerators.2.2.1 targetGenerators.2.2.2),
  let Ξ₀ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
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
      (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
      (AXt : InvertibleSheaf Xt.scheme) (hAXt : IsAmple Xt.scheme AXt)
      (LX : ℕ)
      (φXq : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
      (eXq : Fin (LX + 1) → ℕ)
      (hφXq : ∀ i, ∃ a, φXq i = DirectSum.of _ (eXq i) a)
      (hunitXq : φXq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint X.over))))
      (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
      (hdX : ∀ i, dτ (jX i) = eXq i)
      (LXt : ℕ)
      (φXtq : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
      (eXtq : Fin (LXt + 1) → ℕ)
      (hφXtq : ∀ i, ∃ a, φXtq i = DirectSum.of _ (eXtq i) a)
      (hunitXtq : φXtq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Xt.over))))
      (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
      (hdXt : ∀ i, dτ (jXt i) = eXtq i)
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
      (hbgrade : ∀ k, b𝔸 k ∈ gr (2 - (dτ k : ℤ), (dτ k : ZMod 2)))
      (pXt : ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φXq eXq hφXq hunitXq
          jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt))
      (pX : ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φXq eXq hφXq hunitXq
          jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt))
      (pZ : Fin (r - 1) → ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ))
      (m : 𝔸 = Rτ),
    let w4 := divisorChild4Weights X I r hr codimension g₀ g
    let χ (ξ : Ξ₀) : D →+ ℂ := (w4.1 ξ).comp lat.2.1.1.subtype
    let wgt (ξ : Ξ₀) : ℂ := w4.2.2 ξ
    Continuous ((eqToIso m).toAlgEquiv) → ((eqToIso m).toAlgEquiv) z𝔸 = targetGenerators.1 → ((eqToIso m).toAlgEquiv) a𝔸 = targetGenerators.2.1 →
    (∀ (β₀ : lat₀.2.1.1) (β : D), (β₀ : Λ) = (β : Λ) → ((eqToIso m).toAlgEquiv) (Q𝔸 β₀) = targetGenerators.2.2.1 β) →
    (∀ k, ((eqToIso m).toAlgEquiv) (b𝔸 k) = targetGenerators.2.2.2 k) →
    (∀ k x, ((eqToIso m).toAlgEquiv) (ops.bulkDerivative k x) = opsτ.bulkDerivative k (((eqToIso m).toAlgEquiv) x)) →
    (∀ (ξ : Ξ₀) x, ((eqToIso m).toAlgEquiv) (ops.curveDerivation (w4.2.1 ξ) (w4.2.2 ξ) x) =
      opsτ.curveDerivation (χ ξ) (wgt ξ) (((eqToIso m).toAlgEquiv) x)) →
    (∀ x, ((eqToIso m).toAlgEquiv) (ops.parity x) = opsτ.parity (((eqToIso m).toAlgEquiv) x)) →
    (∀ x, ((eqToIso m).toAlgEquiv) (ops.reflect x) = opsτ.reflect (((eqToIso m).toAlgEquiv) x)) →
    (∀ x, ((eqToIso m).toAlgEquiv) (ops.zEuler x) = opsτ.zEuler (((eqToIso m).toAlgEquiv) x)) →
                    let ρ : R →ₐ[ℂ] 𝔸 := (eqToIso m).toAlgEquiv.symm.toAlgHom.comp σ
                    ∃ supp : Finset {a : ℕ // 0 < a},
                      (∀ k, ∃ w : {a : ℕ // 0 < a} → 𝔸,
                        (∀ i ∈ supp, z𝔸 * w i = w i * z𝔸) ∧
                        ∀ x, ops.bulkDerivative (τIndex k) (ρ x) =
                          ∑ j ∈ supp, w j * ρ (opsR.bulkDerivative j x)) ∧
                      (∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2,
                        ∃ w : {a : ℕ // 0 < a} → 𝔸,
                        (∀ i ∈ supp, z𝔸 * w i = w i * z𝔸) ∧
                        ∀ x, ops.curveDerivation
                            ((divisorChild4Weights X I r hr codimension g₀ g).2.1 ξ)
                            ((divisorChild4Weights X I r hr codimension g₀ g).2.2 ξ) (ρ x) =
                          ρ (opsR.curveDerivation
                            (((divisorChild4Weights X I r hr codimension g₀ g).1 ξ).comp
                              lat.2.1.1.subtype)
                            ((divisorChild4Weights X I r hr codimension g₀ g).2.2 ξ) x) +
                          ∑ j ∈ supp, w j * ρ (opsR.bulkDerivative j x)) ∧
                      (∀ m, ∃ n, ∀ x ∈ F₀ n, ρ x ∈ Fil m) ∧
                      (∀ i x, x ∈ U₀ i → ρ x ∈ 𝒜 i) ∧
                      (∀ i x, x ∈ 𝒜 i → ops.parity x = (-1 : ℤ) ^ i.val • x) ∧
                      ρ sourceGenerators.1 = z𝔸 := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    cd col hcl hcr hvl hvr
  intro parity b one degree hb1 hbdeg P hP bXt hbXt ω enum τIndex hmono dτ hdτ
    d degD wtD data hdata wtDτ dataτ hdataτ R Rτ Aτ energy VSeries mirror T generator
    V hV0 hVT hTV coords sourceGenerators targetGenerators
    EvenIndexτ OddIndexτ Bulkτ weightτ coeffτ hasSeries v σ hv hσsc hσβ hσb hσtr
    gr₀ _ _ U₀ _ F₀ hract topR opsR hrcoord topRτ opsτ Ξ₀
  intro g₀ hg₀ lat₀ ℓX hℓX hiX ℓXt hℓXt hiXt 𝔸 gr _ _ 𝒜 _ Fil AX hAX AXt hAXt
    LX φXq eXq hφXq hunitXq jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
    AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops𝔸 hbgrade
    pXt pX pZ m w4 χ wgt hcont hz𝔸 ha𝔸 hQ𝔸 hb𝔸 hbulk𝔸 hcurve𝔸 hpar𝔸 hrefl𝔸 hzE𝔸
    ρ
  let _ : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  let _ : TopologicalSpace 𝔸 := τ𝔸
  have hdu : du < 0 := by
    show (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0
    split_ifs <;> decide
  obtain ⟨hnD, -, hDdata⟩ := finiteSlice_specialization_canonicalData (X := X) (I := I)
    (r := r) (hr := hr) (codimension := codimension) (g := g) (ω := ω) (dd := d)
    (D := D) (degD := degD) (wtD := wtD) (data := data) (hdata := hdata)
  obtain ⟨hnE, -, hEdata⟩ := finiteSlice_specialization_canonicalData X I r hr codimension g ω
    dτ D degD wtDτ dataτ hdataτ
  have hl := BlowupCoefficientRings.blowupLaurent_eq_laurentGradedCompletion ℂ (r : ℤ) (by decide) hdu
  have hχ : ∀ ξ, w4.2.1 ξ = (w4.1 ξ).comp lat₀.2.1.1.subtype := by
    intro ξ
    ext q
    exact (divisorChild4Weights_snd_fst_apply X I r hr codimension g₀ ω dτ g ξ q).symm
  with_reducible_and_instances
    have hs := @finiteSlice_mirror_support_of_columns X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK cd col hcl hcr hvl hvr
      b one degree hb1 hbdeg P hP bXt hbXt ω enum τIndex hmono dτ hdτ
      wtDτ dataτ V hV0 hVT hTV v hv (fun i => σ (sourceGenerators.2.2.2 i)) hσb
    have hand := @finiteSlice_chart_operators X I _ _ r hr codimension g ω dτ wtDτ dataτ hdataτ
      g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr _ _ 𝒜 _ Fil
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops𝔸 pZ m
    obtain ⟨hact, Q', N', hc', hp', hb', hd'⟩ := hand
    have out := finiteSlice_chart_chain_from_generators (M := ↥D) (degD := degD) (degE := degD)
      (d := d) (t := dτ) (wtD := wtD) (wtE := wtDτ) hdu laur hl hnD hnE data hDdata dataτ hEdata
      enum coords τIndex (fun i => (v i).val) σ hσsc hσβ hσtr hσb hs
      𝔸 m gr₀ gr U₀ 𝒜 F₀ Fil hract hact topR hrcoord opsR τ𝔸 z𝔸 a𝔸 Q' b𝔸 hc' N' hz𝔸
    obtain ⟨s, hB, hC, hf, hp, hpa, hz⟩ := out
    refine ⟨s, ?_, ?_, hf, hp, ?_, hz⟩
    · intro k
      rw [hb']
      exact hB k
    · intro ξ
      rw [hχ ξ, hd']
      exact hC (χ ξ) (wgt ξ)
    · rw [hp']
      exact hpa

end HodgeAtoms
