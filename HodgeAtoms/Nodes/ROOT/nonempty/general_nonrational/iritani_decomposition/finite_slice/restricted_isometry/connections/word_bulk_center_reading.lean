module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.regular_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_graph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.projected_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.bulk_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.divisor_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.product_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.cochain_bases
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.nonzero_sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.line_bundle_chern_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "Ord[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (Y).over) ℂ
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (Y).structureMap

attribute [local irreducible] Scheme.IdealSheafData.blowUp quantumPoincareBasis
/-- The coefficient reading of the center projected series from the bulk coefficient
hypothesis, through the center pullback expansion in the center basis. -/
theorem finiteSlice_word_divisor_center_reading_aux :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)),
    let cn := masterCenterNormalData X I r hr codimension
    let betti (Y : SmoothProjectiveComplexVariety) : Sing[Y] ≃ₗ[ℂ] Ord[Y] :=
      DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    ∀ {ιZ : ℕ → Type} [Fintype (Σ q, ιZ q)]
      (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
      {D : Type} [AddCommMonoid D] {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      {degD : D →+ ℤ} {wtD : D →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} {du : ℤ}
      (laur : LaurentGradedCompletionData ℂ 2 du)
      (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d),
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let Bulk := ({a : {a : ℕ // 0 < a} // Even (d a)} →₀ ℕ) ×
      Finset {a : {a : ℕ // 0 < a} // Odd (d a)}
    ∀ {Rₐ : Type}
      (e : Rₐ → ↥(@coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _
        degD wtD d data)) (cf : D → Bulk → Rₐ → laur.carrier)
      (hcf : ∀ (β : D) (ν : Bulk) (x : Rₐ), coneBulkCoefficient data β ν (e x) = cf β ν x)
      (sign : Bulk → ℤ) (exponent : Bulk → (J →₀ ℕ)) (val : D → Λ)
      (θ : J → ℤ) (enumPF : J ≃ {a : ℕ // 0 < a})
      (hsign : ∀ ν, sign ν =
        bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => enumPF.symm n.val)).get)
      (v : Λ × ℤ → (J →₀ ℕ) → Polynomial (Ord[cn.1]))
      (x : (Σ q, ιZ q) → Rₐ)
      (hy : ∀ (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) (i : Σ q, ιZ q),
        laur.presentation.coefficient z k (cf β ν (x i)) =
          sign ν • (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((v (val β, k) (exponent ν)).coeff z) i.1) i.2),
    let basisZ (i : Σ q, ιZ q) :
        ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n :=
      DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)) i.1
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom (bZ i.1 i.2)))
      ∀ (β : D) (ν : Bulk) (n : ℕ) (k : ℤ), ((v (val β, k) (exponent ν)).coeff n) =
        sign ν • ∑ i, laur.presentation.coefficient n k
          (coneBulkCoefficient data β ν (e (x i))) • ((betti cn.1) (basisZ i)) := by
  intro X I _ _ r hr codimension cn betti ιZ _ bZ D _ Λ J _ _ degD wtD d du laur data Bulk Rₐ
    e cf hcf sign exponent val θ enumPF hsign v x hy basisZ
  haveI : IsLocallyNoetherian cn.1.over.left :=
    inferInstanceAs (IsLocallyNoetherian cn.1.scheme)
  haveI : LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType cn.1.structureMap)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.structureMap)
  haveI : T2Space (ComplexPoint cn.1.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen cn.1.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice
          (AlgebraicGeometry.IsProjective.nonempty_presentation (f := cn.1.over.hom))) z w)
  haveI : SecondCountableTopology (ComplexPoint cn.1.over) :=
    ComplexPoint.secondCountableTopology cn.1.over
  have hc1 : ∀ a : Ord[cn.1], ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) a) = a := by
    intro a
    have h1 := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
    have hinv : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) a = a := by
      refine Eq.trans ?_ (ordinaryCohomologyPullback_id_apply
        (X := TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) a)
      exact congrArg (fun f : TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ⟶
        TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) =>
          ordinaryCohomologyPullback ℂ f.hom a) h1
    rw [hinv]
    exact masterCenterNormalData_pullback_apply X I r hr codimension a
  have hexpand : ∀ z : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ, z =
      ∑ i : (Σ q, ιZ q), ((bZ i.1).repr (z i.1) i.2) • DirectSum.lof ℂ ℕ _ i.1 (bZ i.1 i.2) := by
    haveI : ∀ q, Fintype (ιZ q) := fun q => Fintype.ofEquiv
      (α := {i : (Σ q, ιZ q) // q = i.1})
      ⟨fun i => i.2.symm ▸ i.1.2, fun i2 => ⟨⟨q, i2⟩, rfl⟩,
        fun ⟨⟨q', i2⟩, h⟩ => by cases h; rfl, fun i2 => rfl⟩
    intro z
    apply DirectSum.ext_component (R := ℂ)
    intro q
    rw [map_sum]
    simp only [map_smul, DirectSum.component.of]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : (Σ q, ιZ q) => i.1) (t := Finset.univ.image (fun i : (Σ q, ιZ q) => i.1)) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    rw [Finset.sum_eq_single q]
    · have hfiber : (∑ i ∈ Finset.univ.filter (fun i : (Σ q, ιZ q) => i.1 = q),
          ((bZ i.1).repr (z i.1) i.2) • (if h : i.1 = q then Eq.recOn h (bZ i.1 i.2) else 0))
        = ∑ i2 : ιZ q, ((bZ q).repr (z q) i2) • bZ q i2 := by
        refine Finset.sum_bij (fun i hi => (Finset.mem_filter.1 hi).2 ▸ i.2) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_univ _
        · intro i hi j hj h
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          obtain ⟨q₁, i₁⟩ := i
          obtain ⟨q₂, i₂⟩ := j
          subst hi
          subst hj
          congr
        · intro i2 _
          exact ⟨⟨q, i2⟩, by simp, rfl⟩
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          obtain ⟨q', i2⟩ := i
          subst hi
          simp
      rw [hfiber]
      exact ((bZ q).sum_repr (z q)).symm
    · intro q' _ hq'
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [dif_neg (fun h => hq' (hi.symm.trans h)), smul_zero]
    · intro hq
      have hempty : Finset.univ.filter (fun i : (Σ q, ιZ q) => i.1 = q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hq (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      rw [hempty, Finset.sum_empty]
  have hterm : ∀ i : (Σ q, ιZ q), ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.lof ℂ ℕ _ i.1 (bZ i.1 i.2)) = (betti cn.1) (basisZ i) := by
    intro i
    exact (Stack.ordinaryCohomologyPullback_lof ℂ (TopCat.ofHom (Point.continuousMap cn.2.1.hom))
      i.1 (bZ i.1 i.2)).trans
      ((finiteSlice_cochain_bases cn.1).2.1 i.1
        ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom
          (bZ i.1 i.2))).symm
  intro β ν n k
  have hexp : ((v (val β, k) (exponent ν)).coeff n) =
      ∑ i : (Σ q, ιZ q), ((bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((v (val β, k) (exponent ν)).coeff n) i.1) i.2) •
        ((betti cn.1) (basisZ i)) := by
    conv_lhs => rw [← hc1 (((v (val β, k) (exponent ν)).coeff n)), hexpand (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        ((v (val β, k) (exponent ν)).coeff n)), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hterm i]
  have hsign1 : (sign ν) * (sign ν) = 1 := by
    rw [hsign ν]
    exact QRR.bulkKoszulSign_mul_self _ _
  rw [hexp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcf β ν (x i), hy β ν n k i, ← smul_assoc, smul_smul, hsign1, one_zsmul]


end HodgeAtoms
