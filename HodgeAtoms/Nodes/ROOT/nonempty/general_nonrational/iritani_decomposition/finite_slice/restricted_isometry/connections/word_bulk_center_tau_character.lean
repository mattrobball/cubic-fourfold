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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.cochain_bases
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_add_unit
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.line_bundle_chern_pairing
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_divisor_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.quantum_poincare_basis_homogeneous
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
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

attribute [local irreducible] Scheme.IdealSheafData.blowUp quantumPoincareBasis degreewiseBulkCoordinateCompletion
/-- At the center, the exponential of the degree-two pairing of the regular
product constants is the exponential of `hScalar` times the second Novikov
exponent. -/
theorem finiteSlice_word_bulk_center_tau_character_exp :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩),
    letI : AlgebraicGeometry.IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
    ∀ {ιZ : ℕ → Type}
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (N : ℕ)
    (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ))
    (one : Fin N) (degree : Fin N → ℕ)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun a : Fin N ×ₗ ℕ => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (enum : {n : ℕ // 0 < n} ≃ (Fin N ×ₗ ℕ)),
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let Λ := (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let laur := blowupLaurent ℂ (r : ℤ)
    let cn := masterCenterNormalData X I r hr codimension
    let ex := masterFourierNovikovExponents X I r hr codimension g
    letI : IsLocallyNoetherian cn.1.over.left :=
      inferInstanceAs (IsLocallyNoetherian cn.1.scheme)
    letI : LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType cn.1.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
        cn.1.structureMap)
    letI : T2Space (ComplexPoint cn.1.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen cn.1.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice
            (AlgebraicGeometry.IsProjective.nonempty_presentation (f := cn.1.over.hom))) z w)
    letI : SecondCountableTopology (ComplexPoint cn.1.over) :=
      ComplexPoint.secondCountableTopology cn.1.over
    ∀ (wtD : D →+ ℝ)
      (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _
        (lat.1.2.2.2.comp D.subtype) wtD (fun n => degree (enum n).1 + 2 * (enum n).2)),
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let R := coneBulkCompletedAlgebra data
    let C := productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _) (fun β : D => β.val) enum.symm
    let betti : (Y : SmoothProjectiveComplexVariety) → (Sing[Y] ≃ₗ[ℂ] Ord[Y]) :=
      fun Y => DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    ∀ (LZ : ℕ)
      (φZq : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
      (eZq : Fin (LZ + 1) → ℕ)
      (hφZq : ∀ i, ∃ a, φZq i = DirectSum.of _ (eZq i) a)
      (hunitZq : φZq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint cn.1.over))))
      (uZ : Fin (r - 1) → Fin (LZ + 1) → R),
    let bas_id := (quantumPoincareBasis cn.1 φZq).1.map (betti cn.1)
    let basisZ : (Σ q, ιZ q) → Sing[cn.1] :=
      fun i => DirectSum.of _ i.1
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom
            (bZ i.1 i.2)))
    let shift (j : Fin (r - 1)) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
      letI : IsProjective X.over.hom := X.projective
      letI : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
      letI : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
      letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
      let constants := fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1
      let hj : Ord[cn.1] :=
        DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
            constants.2.2)
      (if l = 0 ∧ m = 0 then hj else 0) -
        (if l = (0, -stride) ∧ m = 0 then
          (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • (1 : Ord[cn.1]) else 0)
    let pointZ (j : Fin (r - 1)) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
      ∑ i, C 0 l m (uZ j i) • betti cn.1 ((quantumPoincareBasis cn.1 φZq).1 i)
    let τid (j : Fin (r - 1)) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
      ∑ i, (C 0 l m (uZ j i) -
        if eZq i = 2 ∧ l = 0 ∧ m = 0 then C 0 0 0 (uZ j i) else 0) • bas_id i
    let divc : Fin (LZ + 1) →
        ↥((TopCat.of (ComplexPoint cn.1.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) 2) :=
      fun i =>
        let T := TopCat.of (ComplexPoint cn.1.over)
        let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φZq i)
        let xQ := (cochainModelComparison ℚ T 2).hom x
        let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
        let yLift := (complexCoefficients (ComplexPoint cn.1.over) 2).1.1 xLift
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
    letI : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
    letI : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
    letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
    ∀ (ha00 : ∀ (j : Fin (r - 1)) (i : Fin (LZ + 1)), eZq i ≠ 2 → C 0 0 0 (uZ j i) = 0)
      (hpoint00 : ∀ j : Fin (r - 1), pointZ j 0 0 =
        DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2)),
    ∀ (j : Fin (r - 1)) (dcur : effectiveNumericalCurveClasses cn.1.structureMap),
      Complex.exp (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
        (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
          (divc l.1) dcur.1 * C 0 0 0 (uZ j l.1))
      = Complex.exp (hScalar r j.val * ((ex.2.2 dcur).2 : ℂ)) := by
    intro X I _ _ r hr codimension g ιZ bZ N b one degree P hP ω enum lat D Λ s stride laur cn ex
      wtD data R C betti LZ φZq eZq hφZq hunitZq uZ bas_id basisZ shift pointZ τid divc ha00 hpoint00 j dcur
    have : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
    have : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
    have : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
    haveI : IsLocallyNoetherian cn.1.over.left :=
      inferInstanceAs (IsLocallyNoetherian cn.1.scheme)
    haveI : LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType cn.1.structureMap)
    haveI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
        cn.1.structureMap)
    haveI : T2Space (ComplexPoint cn.1.over) := cn.2.2.2.2.2.2.2.2.1
    haveI : SecondCountableTopology (ComplexPoint cn.1.over) :=
      cn.2.2.2.2.2.2.2.2.2.1
    have : PathConnectedSpace (ComplexPoint cn.1.over) :=
      HodgeAtoms.BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral cn.1.over
    haveI : ∀ i : ℕ, Module ℚ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift ℂ)) ℂ
        (ModuleCat.of ℂ (ULift ℂ)) i).obj (Opposite.op (TopCat.of (ComplexPoint cn.1.over)))) :=
      fun i => Module.compHom _ (algebraMap ℚ ℂ)
    haveI : SmoothOfRelativeDimension cn.2.2.1 cn.1.over.hom := cn.2.2.2.1
    have hdiv : ∀ i, divc i = DirectSum.component ℂ ℕ
        (fun q => ↥(Hℂ (TopCat.of (ComplexPoint cn.1.over)) q)) 2 (bas_id i) := by
      intro i
      have hcc : ∀ {R : Type} [CommRing R] {M N : ℕ → Type} [∀ n, AddCommGroup (M n)]
          [∀ n, Module R (M n)] [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
          (F : ∀ n, M n ≃ₗ[R] N n) (y : ⨁ n, M n),
          DirectSum.component R ℕ N 2 (DirectSum.congrLinearEquiv F y) =
            F 2 (DirectSum.component R ℕ M 2 y) := by
        intro R _ M N _ _ _ _ F y
        rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component,
          DirectSum.coe_congrLinearEquiv]
        simp only [DirectSum.lmap_apply, LinearEquiv.coe_coe]
      have hcancel : ∀ gam : ↥((TopCat.of (ComplexPoint cn.1.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
          (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) 2).hom
            (complexBettiCompare (TopCat.of (ComplexPoint cn.1.over)) 2 gam) = gam := by
        intro gam
        have hc : Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of (ComplexPoint cn.1.over)) =
            bettiHcCochainIso ℂ (TopCat.of (ComplexPoint cn.1.over)) := by
          apply Iso.ext
          ext j φ
          exact (Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 _ j φ
        rw [complexBettiCompare_eq_choose, hc, cochainModelComparison_eq_homologyMapIso]
        show (HomologicalComplex.homologyMapIso (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint cn.1.over))).symm 2).hom
            ((HomologicalComplex.homologyMapIso (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint cn.1.over))) 2).hom gam) = gam
        simp only [HomologicalComplex.homologyMapIso_hom, Iso.symm_hom]
        rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
          HomologicalComplex.homologyMap_id]
        rfl
      have hraw : ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
            (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint cn.1.over))).symm).toLinearEquiv
            (DirectSum.component ℚ ℕ (fun n => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)) 2 (φZq i)) =
          (cochainModelComparison ℚ (TopCat.of (ComplexPoint cn.1.over)) 2).hom
            (DirectSum.component ℚ ℕ (fun n => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)) 2 (φZq i)) := by
        rw [cochainModelComparison_eq_homologyMapIso]
        rfl
      have step1 : DirectSum.component ℂ ℕ _ 2 (bas_id i) =
          (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) 2).hom
            (DirectSum.component ℂ ℕ (fun n => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n)) 2
              ((quantumPoincareBasis cn.1 φZq).1 i)) := hcc _ _
      rw [step1]
      have hfst := quantumPoincareBasis_fst_apply cn.1 φZq i
      have hunlift : complexPointULiftToBetti cn.1.over = _ :=
        congrArg DirectSum.congrLinearEquiv (funext fun n =>
          congrArg (fun e => (actualComplexPointSingularCohomologyULiftIso cn.1.over ℂ n).toLinearEquiv.trans e)
            (complexBettiCompare_eq_choose (TopCat.of (ComplexPoint cn.1.over)) n))
      rw [hfst, hunlift, hcc]
      rw [show ((Iso.refl _).trans ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of (ComplexPoint cn.1.over))))).toLinearEquiv =
          complexBettiCompare (TopCat.of (ComplexPoint cn.1.over)) 2 from
        (complexBettiCompare_eq_choose (TopCat.of (ComplexPoint cn.1.over)) 2).symm]
      simp only [LinearEquiv.trans_apply]
      refine Eq.trans ?_ (hcancel _).symm
      have hcompTot : ∀ x : ⨁ n, (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift ℚ)) ℚ (ModuleCat.of ℚ (ULift ℚ)) n).obj (Opposite.op (TopCat.of (ComplexPoint cn.1.over))),
          DirectSum.component ℂ ℕ _ 2
            (((smoothProjectiveTotalBettiCoefficientComparison cn.1.over).1) (1 ⊗ₜ[ℚ] x)) =
            (complexCoefficients (ComplexPoint cn.1.over) 2).1.1 (DirectSum.component ℚ ℕ _ 2 x) := by
        intro x
        have h := (smoothProjectiveTotalBettiCoefficientComparison cn.1.over).2 (1 : ℂ) x
        simp only [h, map_smul, one_smul, ← DirectSum.apply_eq_component,
          DirectSum.lmap_apply]
      rw [hcompTot, hcc]
      simp only [LinearEquiv.trans_apply]
      show (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint cn.1.over))).1 2).hom.hom
            ((complexCoefficients (ComplexPoint cn.1.over) 2).1.1
              ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint cn.1.over))).1 2).inv.hom
                ((cochainModelComparison ℚ (TopCat.of (ComplexPoint cn.1.over)) 2).hom
                  (DirectSum.component ℚ ℕ (fun n => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)) 2 (φZq i))))) = _
      rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso,
        actualComplexPointSingularCohomologyULiftIso_eq_mapIso]
      rfl
    have heZq0 : eZq 0 = 0 := by
      obtain ⟨a, ha⟩ := hφZq 0
      rw [hunitZq] at ha
      by_contra hne
      have hcomp := congrArg (DirectSum.component ℚ ℕ
        (fun n => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)) 0) ha
      rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne), DirectSum.of_eq_same] at hcomp
      exact (AlgebraicTopology.Singular.cohomologyUnitZero_ne_zero ℚ
        (TopCat.of (ComplexPoint cn.1.over))) hcomp
    have hpoint_eq : pointZ j 0 0 = ∑ i, C 0 0 0 (uZ j i) • bas_id i := rfl
    have hcomp_sum : (∑ i, C 0 0 0 (uZ j i) • divc i)
        = hScalar r j.val • complexIntegralClass (TopCat.of (ComplexPoint cn.1.over)) 2
            (algebraicLineBundleFirstChernClass cn.1.over cn.2.2.1
              ((FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj
                cn.2.2.2.2.2.2.1)) := by
      have h1 : (∑ i, C 0 0 0 (uZ j i) • divc i)
          = DirectSum.component ℂ ℕ (fun q => ↥(Hℂ (TopCat.of (ComplexPoint cn.1.over)) q)) 2
            (pointZ j 0 0) := by
        rw [hpoint_eq, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, ← hdiv i]
      have h2 : DirectSum.component ℂ ℕ (fun q => ↥(Hℂ (TopCat.of (ComplexPoint cn.1.over)) q)) 2
            (pointZ j 0 0)
          = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2 := by
        rw [hpoint00 j]
        simp
      have h3 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2
          = hScalar r j.val • complexIntegralClass (TopCat.of (ComplexPoint cn.1.over)) 2
            (algebraicLineBundleFirstChernClass cn.1.over cn.2.2.1
              ((FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj
                cn.2.2.2.2.2.2.1)) := by
        haveI : SmoothOfRelativeDimension cn.2.2.1 cn.1.over.hom := cn.2.2.2.1
        haveI : IsProjective cn.1.over.hom := cn.1.projective
        haveI : T2Space (ComplexPoint cn.1.over) := cn.2.2.2.2.2.2.2.2.1
        haveI : SecondCountableTopology (ComplexPoint cn.1.over) :=
          cn.2.2.2.2.2.2.2.2.2.1
        have hrho : cn.2.2.2.2.2.2.2.2.2.2.2.2 =
            complexIntegralClass (TopCat.of (ComplexPoint cn.1.over)) 2
              (algebraicLineBundleFirstChernClass cn.1.over cn.2.2.1
                ((FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj
                  cn.2.2.2.2.2.2.1)) := by
          have h1 : algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
              ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) =
              DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint cn.1.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
                cn.2.2.2.2.2.2.2.2.2.2.2.2 :=
            masterCenterNormalData_rho_eq X I r hr codimension
          have h2 := algebraicBundleChernClass_one cn.1.over cn.2.2.1 r cn.2.2.2.2.2.2.1
            ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) rfl
          rw [algebraicVectorBundleFirstChernClass_eq_determinant] at h2
          have h3 := congrArg (DirectSum.component ℂ ℕ _ 2) (h1.symm.trans h2)
          rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component] at h3
          exact h3
        have hconst : (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2 =
            hScalar r j.val • cn.2.2.2.2.2.2.2.2.2.2.2.2 := by
          rw [fourierInitialConstants.eq_def]
          dsimp only []
          rfl
        have htop : TopCat.ofHom (Point.continuousMap cn.2.1.hom) =
            𝟙 (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) :=
          (masterCenterNormalData_inducedTopCat_id X I r hr codimension).2
        have htop2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2 =
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2 := by
          rw [htop]
          exact singularCohomologyMap_id_apply 2 _
        rw [htop2, hconst, hrho]
        exact rfl
      rw [h1, h2, h3]
    have hsum_eq : (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
          (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
            (divc l.1) dcur.1 * C 0 0 0 (uZ j l.1))
        = (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
            (∑ i, C 0 0 0 (uZ j i) • divc i) dcur.1 := by
      have hF : ∀ i : Fin (LZ + 1), ¬ (i ≠ 0 ∧ ((eZq i : ℤ) = 2)) →
          (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
              (divc i) dcur.1 * C 0 0 0 (uZ j i) = 0 := by
        intro i hi
        by_cases hdeg : eZq i = 2
        · have hi0 : i = 0 := by
            by_contra h0
            exact hi ⟨h0, by exact_mod_cast hdeg⟩
          subst hi0
          rw [ha00 j 0 (by rw [heZq0]; norm_num)]
          simp
        · rw [ha00 j i hdeg]
          simp
      calc (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
              (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
                (divc l.1) dcur.1 * C 0 0 0 (uZ j l.1))
          = ∑ i ∈ Finset.univ.filter (fun i => i ≠ 0 ∧ ((eZq i : ℤ) = 2)),
              (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
                (divc i) dcur.1 * C 0 0 0 (uZ j i) :=
            (Finset.sum_subtype (Finset.univ.filter (fun i => i ≠ 0 ∧ ((eZq i : ℤ) = 2))) (by simp)
              (fun i => (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
                (divc i) dcur.1 * C 0 0 0 (uZ j i))).symm
        _ = ∑ i, (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
              (divc i) dcur.1 * C 0 0 0 (uZ j i) :=
            Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi =>
              hF i (by simpa using hi))
        _ = ∑ i, C 0 0 0 (uZ j i) *
              (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
                (divc i) dcur.1 :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
              (∑ i, C 0 0 0 (uZ j i) • divc i) dcur.1 := by
            have aux : ∀ s : Finset (Fin (LZ + 1)),
                (∑ i ∈ s, C 0 0 0 (uZ j i) •
                  (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose (divc i)) dcur.1 =
                ∑ i ∈ s, C 0 0 0 (uZ j i) *
                  (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose (divc i) dcur.1 := by
              intro s
              induction s using Finset.induction with
              | empty => simp
              | insert a s ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidHom.add_apply, ih,
                    AddMonoidHom.smul_apply, smul_eq_mul]
            rw [map_sum]
            simp only [map_smul]
            exact (aux Finset.univ).symm
    rw [hsum_eq, hcomp_sum]
    congr 1
    have : SmoothOfRelativeDimension cn.2.2.1 cn.1.over.hom := cn.2.2.2.1
    have hpair := numericalPairing_complexIntegral_chern cn.1.over
      (TopologicalSpace.dim cn.1.over.left) cn.2.2.1
      ((FiniteLocallyFreeSheaf.determinant cn.1.scheme r).obj cn.2.2.2.2.2.2.1) dcur.1
    rw [map_smul, AddMonoidHom.smul_apply, smul_eq_mul, hpair,
      show ex = masterFourierNovikovExponents X I r hr codimension g from rfl,
      masterFourierNovikovExponents_center_snd]

/-- At the center, the target point minus shift vanishes at the origin and at the
residual translated phase, the degree-two constants of the regular product are
those of the initial constant, the identity character is the exponential of
`hScalar` times the second Novikov exponent, and changing `τ` by that residual
unit phase does not change the bulk derivative. -/
theorem finiteSlice_word_bulk_center_tau_character :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩),
    letI : AlgebraicGeometry.IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
    ∀ {ιZ : ℕ → Type}
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (N : ℕ)
    (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ))
    (one : Fin N) (degree : Fin N → ℕ)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun a => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (enum : {n : ℕ // 0 < n} ≃ (Fin N ×ₗ ℕ)),
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let Λ := (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let laur := blowupLaurent ℂ (r : ℤ)
    let cn := masterCenterNormalData X I r hr codimension
    let ex := masterFourierNovikovExponents X I r hr codimension g
    letI : IsLocallyNoetherian cn.1.over.left :=
      inferInstanceAs (IsLocallyNoetherian cn.1.scheme)
    letI : LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType cn.1.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
        cn.1.structureMap)
    letI : T2Space (ComplexPoint cn.1.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen cn.1.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice
            (AlgebraicGeometry.IsProjective.nonempty_presentation (f := cn.1.over.hom))) z w)
    letI : SecondCountableTopology (ComplexPoint cn.1.over) :=
      ComplexPoint.secondCountableTopology cn.1.over
    ∀ (wtD : D →+ ℝ)
      (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _
        (lat.1.2.2.2.comp D.subtype) wtD (fun n => degree (enum n).1 + 2 * (enum n).2)),
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let R := coneBulkCompletedAlgebra data
    let C := productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _) (fun β : D => β.val) enum.symm
    let betti : (Y : SmoothProjectiveComplexVariety) → (Sing[Y] ≃ₗ[ℂ] Ord[Y]) :=
      fun Y => DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    ∀ (LZ : ℕ)
      (φZq : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
      (eZq : Fin (LZ + 1) → ℕ)
      (hφZq : ∀ i, ∃ a, φZq i = DirectSum.of _ (eZq i) a)
      (hunitZq : φZq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint cn.1.over))))
      (uZ : Fin (r - 1) → Fin (LZ + 1) → R),
    let bas_id := (quantumPoincareBasis cn.1 φZq).1.map (betti cn.1)
    let basisZ : (Σ q, ιZ q) → Sing[cn.1] :=
      fun i => DirectSum.of _ i.1
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom
            (bZ i.1 i.2)))
    let shift (j : Fin (r - 1)) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
      letI : IsProjective X.over.hom := X.projective
      letI : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
      letI : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
      letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
      let constants := fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1
      let hj : Ord[cn.1] :=
        DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
            constants.2.2)
      (if l = 0 ∧ m = 0 then hj else 0) -
        (if l = (0, -stride) ∧ m = 0 then
          (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • (1 : Ord[cn.1]) else 0)
    let pointZ (j : Fin (r - 1)) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
      ∑ i, C 0 l m (uZ j i) • betti cn.1 ((quantumPoincareBasis cn.1 φZq).1 i)
    let τid (j : Fin (r - 1)) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
      ∑ i, (C 0 l m (uZ j i) -
        if eZq i = 2 ∧ l = 0 ∧ m = 0 then C 0 0 0 (uZ j i) else 0) • bas_id i
    let divc : Fin (LZ + 1) →
        ↥((TopCat.of (ComplexPoint cn.1.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) 2) :=
      fun i =>
        let T := TopCat.of (ComplexPoint cn.1.over)
        let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φZq i)
        let xQ := (cochainModelComparison ℚ T 2).hom x
        let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
        let yLift := (complexCoefficients (ComplexPoint cn.1.over) 2).1.1 xLift
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
    ∀ (hreindex : ∀ j : Fin (r - 1), FourierCoefficientReindex (fun l : Λ × ℤ => (l.1, stride * l.2))
        (P.center j).primary (fun l m => pointZ j l m - shift j l m))
      (B : Ord[cn.1] ≃ₗ[ℂ] Module.Dual ℂ Ord[cn.1])
      (cor : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List Ord[cn.1] →
        Module.Dual ℂ Ord[cn.1])
      (hBcor : OrdinaryFundamentalSolutionInputs cn.1 B cor)
      (v : Λ × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial Ord[cn.1]),
    (∀ i, ∃ e, bas_id i = DirectSum.of _ (eZq i) e) ∧
    (∀ i : Σ q, ιZ q, betti cn.1 (basisZ i) =
      DirectSum.of _ i.1 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom
        (bZ i.1 i.2))) ∧
    (∀ (j : Fin (r - 1)) (i : Fin (LZ + 1)), eZq i ≠ 2 → C 0 0 0 (uZ j i) = 0) ∧
    (∀ j : Fin (r - 1), τid j 0 0 = 0) ∧
    (∀ (j : Fin (r - 1)) (dcur : effectiveNumericalCurveClasses cn.1.structureMap),
      Complex.exp (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
        (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
          (divc l.1) dcur.1 * C 0 0 0 (uZ j l.1))
      = Complex.exp (hScalar r j.val * ((ex.2.2 dcur).2 : ℂ))) ∧
    (∀ j : Fin (r - 1), (fun l m => pointZ j l m - shift j l m)
      = fun l m => τid j l m
        + (if m = 0 then
            (if l = (0, -stride) then ((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val else 0) •
              (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ) else 0)) ∧
    ∀ (j : Fin (r - 1)) (a : Fin N ×ₗ ℕ) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      bulkVPrime cn.1
        (fun i => 2 - (((fun n => degree (enum n).1 + 2 * (enum n).2) (enum.symm i)) : ℤ))
        (fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β))
        (fun dcur => Complex.exp (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
          (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
            (divc l.1) dcur.1 * C 0 0 0 (uZ j l.1)))
        bas_id eZq B cor (τid j) v a l m
      = bulkVPrime cn.1 (fun a => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))
        (fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β))
        (fun dcur => Complex.exp (hScalar r j.val * ((ex.2.2 dcur).2 : ℂ)))
        bas_id eZq B cor (fun l m => pointZ j l m - shift j l m) v a l m := by
  intro X I _ _ r hr codimension g ιZ bZ N b one degree P hP ω enum lat D Λ s stride laur cn ex
    wtD data R C betti LZ φZq eZq hφZq hunitZq uZ bas_id basisZ shift pointZ τid divc hreindex B cor
    hBcor v
  have : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
  have : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
  have : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
  haveI : IsLocallyNoetherian cn.1.over.left :=
    inferInstanceAs (IsLocallyNoetherian cn.1.scheme)
  haveI : LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType cn.1.structureMap)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
      cn.1.structureMap)
  haveI : T2Space (ComplexPoint cn.1.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen cn.1.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice
          (AlgebraicGeometry.IsProjective.nonempty_presentation (f := cn.1.over.hom))) z w)
  haveI : SecondCountableTopology (ComplexPoint cn.1.over) :=
    ComplexPoint.secondCountableTopology cn.1.over
  have hstride_pos : (0 : ℤ) < stride := by
    have hne : (r : ℤ) - 1 ≠ 0 := by omega
    show (0 : ℤ) < (s : ℤ) / ((r : ℤ) - 1)
    rw [ramificationIndex_natCast]
    simp only [Int.even_natCast]
    split_ifs
    · rw [Int.ediv_self hne]; norm_num
    · rw [Int.mul_ediv_cancel _ hne]; norm_num
  have hstride_ne : stride ≠ 0 := ne_of_gt hstride_pos
  have hscale_inj : Function.Injective (fun l : Λ × ℤ => (l.1, stride * l.2)) := by
    intro a b hab
    have h1 : a.1 = b.1 := (Prod.ext_iff.mp hab).1
    have h2 : stride * a.2 = stride * b.2 := (Prod.ext_iff.mp hab).2
    exact Prod.ext h1 (mul_left_cancel₀ hstride_ne h2)
  have hbound : ∀ j : Fin (r - 1), ∀ k : ℤ, k ≤ 0 →
      (P.center j).primary (0, k) 0 = 0 ∧ (P.center j).regular (0, k) 0 = if k = 0 then 1 else 0 := by
    intro j
    obtain ⟨bound, -, -, -, -, horigin⟩ :=
      geometricFourierUnitFactorization_center_bound X I r hr codimension g N b one degree P hP j
    exact horigin
  have hτtgt00 : ∀ j : Fin (r - 1), pointZ j 0 0 - shift j 0 0 = 0 := by
    intro j
    have hscale0 : (fun l : Λ × ℤ => (l.1, stride * l.2)) (0, 0) = (0, 0) :=
      Prod.ext rfl (mul_zero _)
    have e1 := fourierCoefficientReindex_apply_of_injective (hreindex j) hscale_inj (0, 0) 0
    rw [(hbound j 0 le_rfl).1] at e1
    have hz : ((0, 0) : Λ × ℤ) = 0 := rfl
    simpa [hz] using e1
  have hτphase : ∀ j : Fin (r - 1), pointZ j (0, -stride) 0 - shift j (0, -stride) 0 = 0 := by
    intro j
    have hscale0 : (fun l : Λ × ℤ => (l.1, stride * l.2)) (0, -1) = (0, -stride) :=
      Prod.ext rfl (by simp)
    have e1 := fourierCoefficientReindex_apply_of_injective (hreindex j) hscale_inj (0, -1) 0
    rw [(hbound j (-1) (by norm_num)).1] at e1
    simpa using e1
  have hshift00 : ∀ j : Fin (r - 1), shift j 0 0 =
      DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
          (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
            cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2) := by
    intro j
    have hne : ¬ ((0 : Λ × ℤ) = (0, -stride)) := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
      omega
    dsimp only [shift]
    simp [hne]
  have hpoint00 : ∀ j : Fin (r - 1), pointZ j 0 0 =
      DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
          (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
            cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2) := by
    intro j
    rw [← hshift00 j]
    exact sub_eq_zero.mp (hτtgt00 j)
  have hcdeg : ∀ i, ∃ e, bas_id i = DirectSum.of _ (eZq i) e := by
    intro i
    obtain ⟨a, ha⟩ := quantumPoincareBasis_fst_homogeneous cn.1 φZq eZq hφZq i
    refine ⟨(cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) (eZq i)).toLinearEquiv a, ?_⟩
    have h1 : bas_id i = DirectSum.congrLinearEquiv
        (fun n => (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) n).toLinearEquiv)
        ((quantumPoincareBasis cn.1 φZq).1 i) := rfl
    rw [h1, ha]
    exact congrLinearEquiv_of _ _ _
  have hbZord : ∀ i : Σ q, ιZ q, betti cn.1 (basisZ i) =
      DirectSum.of _ i.1 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom
        (bZ i.1 i.2)) := by
    intro i
    exact (finiteSlice_cochain_bases cn.1).2.1 i.1 _
  have ha00 : ∀ (j : Fin (r - 1)) (i : Fin (LZ + 1)), eZq i ≠ 2 → C 0 0 0 (uZ j i) = 0 := by
    intro j i hi
    have hpoint_eq : pointZ j 0 0 = ∑ k, C 0 0 0 (uZ j k) • bas_id k := rfl
    have hrepr : C 0 0 0 (uZ j i) = bas_id.repr (pointZ j 0 0) i := by
      rw [hpoint_eq, bas_id.repr_sum_self]
    rw [hrepr, hpoint00 j]
    by_contra hne
    have hne2 : (quantumPoincareBasis cn.1 φZq).1.repr
        ((betti cn.1).symm (DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
            (fourierInitialConstants X.over I cn.2.2.1 r j.val hr
              cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2))) i ≠ 0 := by
      simpa only [bas_id, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.coe_coe] using hne
    exact hi ((finiteSlice_cochain_bases cn.1).2.2 φZq eZq hφZq _ i hne2)
  have hτid00 : ∀ j : Fin (r - 1), τid j 0 0 = 0 := by
    intro j
    apply Finset.sum_eq_zero
    intro i _
    by_cases hdeg : eZq i = 2
    · simp [hdeg]
    · simp [hdeg, ha00 j i hdeg]
  have hchar : ∀ (j : Fin (r - 1)) (dcur : effectiveNumericalCurveClasses cn.1.structureMap),
      Complex.exp (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
        (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
          (divc l.1) dcur.1 * C 0 0 0 (uZ j l.1))
      = Complex.exp (hScalar r j.val * ((ex.2.2 dcur).2 : ℂ)) :=
    finiteSlice_word_bulk_center_tau_character_exp X I r hr codimension g bZ N b one degree
      P hP ω enum wtD data LZ φZq eZq hφZq hunitZq uZ ha00 hpoint00
  have hτeq : ∀ j : Fin (r - 1), (fun l m => pointZ j l m - shift j l m)
      = fun l m => τid j l m
        + (if m = 0 then
            (if l = (0, -stride) then ((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val else 0) •
              (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ) else 0) := by
    intro j
    funext l m
    have hne0 : ¬ ((0 : Λ × ℤ) = (0, -stride)) := by
      intro h
      have h2 : (0 : ℤ) = -stride := congrArg Prod.snd h
      omega
    have hnephase0 : ¬ ((0, -stride) = (0 : Λ × ℤ)) := by
      intro h
      have h2 : -stride = (0 : ℤ) := congrArg Prod.snd h
      omega
    by_cases hm : m = 0
    · subst hm
      by_cases hl0 : l = 0
      · subst hl0
        simp only [hτtgt00 j, hτid00 j, hne0, zero_smul, add_zero, false_and, and_false, and_true, true_and, ↓reduceIte]
      · by_cases hlphase : l = (0, -stride)
        · subst hlphase
          have hshiftphase : shift j (0, -stride) 0 =
              -((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) •
                (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ)) := by
            dsimp only [shift]
            simp only [hnephase0, zero_sub, false_and, and_false, and_true, true_and, ↓reduceIte]
          have hpointphase : pointZ j (0, -stride) 0 =
              -((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) •
                (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ)) := by
            have h := hτphase j
            rw [hshiftphase] at h
            have h' : pointZ j (0, -stride) 0 +
                ((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) •
                  (1 : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ)) = 0 := by
              simpa using h
            exact eq_neg_of_add_eq_zero_left h'
          have hτidphase : τid j (0, -stride) 0 = pointZ j (0, -stride) 0 := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [hnephase0, bas_id, Module.Basis.map_apply, sub_zero, false_and, and_false, and_true, true_and, ↓reduceIte]
          simp only [hshiftphase, hpointphase, hτidphase, sub_neg_eq_add, neg_add_cancel, false_and, and_false, and_true, true_and, ↓reduceIte]
        · have hshift0 : shift j l 0 = 0 := by
            dsimp only [shift]
            simp only [hl0, hlphase, sub_self, false_and, and_false, and_true, true_and, ↓reduceIte]
          have hτidpt : τid j l 0 = pointZ j l 0 := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [hl0, bas_id, Module.Basis.map_apply, sub_zero, false_and, and_false, and_true, true_and, ↓reduceIte]
          simp only [hshift0, hτidpt, hlphase, sub_zero, zero_smul, add_zero, false_and, and_false, and_true, true_and, ↓reduceIte]
    · have hshift0 : shift j l m = 0 := by
        dsimp only [shift]
        simp only [hm, sub_self, false_and, and_false, and_true, true_and, ↓reduceIte]
      have hτidpt : τid j l m = pointZ j l m := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hm, bas_id, Module.Basis.map_apply, sub_zero, false_and, and_false, and_true, true_and, ↓reduceIte]
      simp only [hshift0, hτidpt, hm, sub_zero, add_zero, false_and, and_false, and_true, true_and, ↓reduceIte]
  have hbulk_prime : ∀ (j : Fin (r - 1)) (a : Fin N ×ₗ ℕ) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      bulkVPrime cn.1
        (fun i => 2 - (((fun n => degree (enum n).1 + 2 * (enum n).2) (enum.symm i)) : ℤ))
        (fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β))
        (fun dcur => Complex.exp (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
          (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
            (divc l.1) dcur.1 * C 0 0 0 (uZ j l.1)))
        bas_id eZq B cor (τid j) v a l m
      = bulkVPrime cn.1 (fun a => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))
        (fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β))
        (fun dcur => Complex.exp (hScalar r j.val * ((ex.2.2 dcur).2 : ℂ)))
        bas_id eZq B cor (fun l m => pointZ j l m - shift j l m) v a l m := by
    intro j a l m
    have hθeq : (fun i => 2 - (((fun n => degree (enum n).1 + 2 * (enum n).2) (enum.symm i)) : ℤ))
        = (fun a => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) := by
      funext i
      show 2 - ((degree (enum (enum.symm i)).1 + 2 * (enum (enum.symm i)).2 : ℕ) : ℤ) =
        2 - (degree i.1 : ℤ) - 2 * (i.2 : ℤ)
      rw [Equiv.apply_symm_apply]
      push_cast
      ring
    rw [hθeq]
    have hchareq : (fun dcur => Complex.exp (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
          (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
            (divc l.1) dcur.1 * C 0 0 0 (uZ j l.1)))
        = (fun dcur => Complex.exp (hScalar r j.val * ((ex.2.2 dcur).2 : ℂ))) :=
      funext (hchar j)
    rw [hchareq, hτeq j]
    exact ((connection_add_unit cn.1 (fun a => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))
      (fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β))
      (fun dcur => Complex.exp (hScalar r j.val * ((ex.2.2 dcur).2 : ℂ)))
      bas_id eZq hcdeg B cor hBcor (τid j)
      (fun l => if l = (0, -stride) then ((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val else 0)
      v l m).1 a).symm
  exact ⟨hcdeg, hbZord, ha00, hτid00, hchar, hτeq, hbulk_prime⟩

end HodgeAtoms
