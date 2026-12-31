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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.center_evaluated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.parity_refl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.mirror_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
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
/-- The regular divisor formula at the unshifted center point. -/
theorem finiteSlice_pole_unshifted :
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
    ∀ (N : ℕ)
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
    let du : ℤ := if Even (r : ℤ) then -2 else -1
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
      (jc : Fin (r - 1))
      (cZ : Multiplicative Cur[cn.1] → R)
      (uZ : Fin (r - 1) → Fin (LZ + 1) → R)
      (mZ : Fin (r - 1) → (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1])),
    let bas_id := (quantumPoincareBasis cn.1 φZq).1.map (betti cn.1)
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
    let τid (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
      ∑ i, (((fun n w l m => (productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _)
          (fun β : D => β.val) enum.symm n l m) w) 0 (uZ jc i) l m) -
        if eZq i = 2 ∧ l = 0 ∧ m = 0 then
          ((fun n w l m => (productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _)
            (fun β : D => β.val) enum.symm n l m) w) 0 (uZ jc i) 0 0) else 0) • bas_id i
    ∀ [topR : TopologicalSpace R]
      (z a₀ : R) (Q : D → R) (β : {n : ℕ // 0 < n} → R)
      (hcoord : LaurentConeBulkCoordinatesOn du laur D (lat.1.2.2.2.comp D.subtype) wtD
        (fun n => degree (enum n).1 + 2 * (enum n).2) data R topR z a₀ Q β)
      (hz : z = (laurentConeBulkGenerators du laur D (lat.1.2.2.2.comp D.subtype) wtD
        (fun n => degree (enum n).1 + 2 * (enum n).2) data).1)
      (ops : LaurentConeBulkOperators R D (fun n => degree (enum n).1 + 2 * (enum n).2) z a₀ Q β)
      (gr : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr] [SupercommutativeAlgebra R gr]
      (U : ZMod 2 → Submodule ℂ R) [GradedAlgebra U] (F₀ : ℕ → Ideal R)
      (hact : IsActualConeBulkStructure data (@AlgEquiv.refl ℂ R _ _ _) gr U F₀),
    let upZ (δ : R →ₗ[ℂ] R) (y : Sing[cn.1]) (x : R ⊗[ℂ] Sing[cn.1]) : R ⊗[ℂ] Sing[cn.1] :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor Sing[cn.1] x +
        (mZ jc) ((1 : R) ⊗ₜ[ℂ] y + δ.rTensor Sing[cn.1]
          (∑ i, uZ jc i ⊗ₜ[ℂ] (quantumPoincareBasis cn.1 φZq).1 i)) x
    ∀ (E : InvertibleSheaf cn.1.scheme) (hE : IsAmple cn.1.scheme E)
      (B : Ord[cn.1] ≃ₗ[ℂ] Module.Dual ℂ Ord[cn.1])
      (cor : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List Ord[cn.1] →
        Module.Dual ℂ Ord[cn.1])
      (hBcor : OrdinaryFundamentalSolutionInputs cn.1 B cor)
      (v : R ⊗[ℂ] Sing[cn.1])
      (v_poly : Λ × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial Ord[cn.1])
      (hfinite : ∀ b : D,
        let bounded := fun d : effectiveNumericalCurveClasses cn.1.structureMap =>
          ∃ a : D, a.val = ((fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 d)).1 ∧
            wtD a ≤ wtD b
        {d | bounded d}.Finite)
      (hv : ∀ (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) (n : ℕ),
        (v_poly l m).coeff n = tensorCoefficient
          (DirectSum.congrLinearEquiv fun n =>
            (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) n).toLinearEquiv).toLinearMap
          (productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _) (fun β : D => β.val) enum.symm
            n l m)
          ((TensorProduct.comm ℂ Sing[cn.1] R).symm v))
      {Ξ : Type} (κ : Ξ → Sing[cn.1]) (χ : Ξ → D →+ ℂ) (w : Ξ → ℂ) (ξ : Ξ)
      (eta : Λ →+ ℂ) (heta : ∀ q : D, eta q.val = χ ξ q)
      (ρ : Λ × ℤ →+ ℂ) (hρ : ∀ p, ρ p = eta p.1 + (p.2 : ℂ) * w ξ)
      (a : ℂ) (ha : ρ (0,(s : ℤ)) = -a)
      (hκ : ∀ i, (quantumPoincareBasis cn.1 φZq).1.repr (κ ξ) i ≠ 0 → eZq i = 2)
      (hexp : ∀ (β : Multiplicative Cur[cn.1]) (n : ℕ) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
        C n l m (cZ β) =
          if n = 0 ∧ l = (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β.toAdd) ∧ m = 0
          then 1 else 0)
      (hufree : ∀ (i : Fin (LZ + 1)) (n : ℕ), n ≠ 0 → ∀ (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
        C n l m (uZ jc i) = 0)
      (hs : finiteSliceRegularProduct R gr U F₀ cn.1 φZq eZq hφZq cZ (uZ jc) (mZ jc))
      (hwt_pos : ∀ m : D, m ≠ 0 → 0 < wtD m)
      (hwt_fin : ∀ B : ℝ, {m : D | wtD m < B}.Finite),
    let character := fun dcur => Complex.exp (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
          (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
            (divc l.1) (dcur : Cur[cn.1]).1 * C 0 0 0 (uZ jc l.1))
      ∀ (pbz : ℕ) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      tensorCoefficient (betti cn.1).toLinearMap (C pbz l m)
          ((TensorProduct.comm ℂ Sing[cn.1] R).symm (upZ (ops.curveDerivation (χ ξ) (w ξ)) (κ ξ) v))
        = (divisorVPrime cn.1
          (fun i => 2 - (((fun n => degree (enum n).1 + 2 * (enum n).2) (enum.symm i)) : ℤ))
          (fun β => (fun l : Λ × ℤ => (l.1,stride*l.2)) (ex.2.2 β))
          character bas_id eZq B cor ρ (betti cn.1 (κ ξ)) τid v_poly l m).coeff pbz := by
  intro X I _ _ r hr codimension g N b one degree P hP ω enum lat D Λ s stride du laur cn ex wtD data
    R C betti LZ φZq eZq hφZq hunitZq jc cZ uZ mZ bas_id divc τid topR z a₀ Q β hcoord hz ops gr _
    _ U _ F₀ hact upZ E hE B cor hBcor v v_poly hfinite hv Ξ κ χ w ξ eta heta ρ hρ a ha hκ hexp hufree hs hwt_pos hwt_fin character pbz l m
  have hdu : du < 0 := by
    show (if Even (r : ℤ) then -2 else -1) < 0
    split_ifs <;> norm_num
  have hwt_nonneg : ∀ β : D, 0 ≤ wtD β := by
    intro β
    by_cases hβ : β = 0
    · rw [hβ, map_zero]
    · exact (hwt_pos β hβ).le
  haveI : Finset.HasAntidiagonal D := by
    refine ⟨fun c => ((hwt_fin (wtD c + 1)).prod (hwt_fin (wtD c + 1))).toFinset.filter
      (fun p => p.1 + p.2 = c), ?_⟩
    intro c p
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, -⟩, h3⟩; exact h3
    · intro h3
      have hsum : wtD p.1 + wtD p.2 = wtD c := by rw [← map_add, h3]
      refine ⟨⟨?_, ?_⟩, h3⟩ <;> have hnn := hwt_nonneg p.1 <;> have hnn2 := hwt_nonneg p.2 <;>
        linarith
  let hdb : {a : ℕ // 0 < a} → ℕ := fun n => degree (enum n).1 + 2 * (enum n).2
  let hexponent : effectiveNumericalCurveClasses cn.1.structureMap → Λ × ℤ :=
    fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β)
  have hc := by
    refine (@finiteSlice_regular_identity_coefficients
      hdb du hdu laur D _ _
      (lat.1.2.2.2.comp D.subtype) wtD data hwt_pos hwt_fin topR
      gr _ _ U _ F₀ cn.1 E hE LZ φZq eZq hφZq hunitZq cZ (uZ jc) (mZ jc) hs z a₀ Q β hcoord hz ops
      hact Λ (Fin N ×ₗ ℕ) _ _ (fun β : D => β.val)
      (fun a b h => Subtype.ext h) (fun x y => rfl) enum.symm
      hexponent ?_ hufree B cor hBcor Ξ κ χ w (enum ⟨1,by decide⟩) ξ eta heta ρ hρ
      v v_poly (fun b => Or.inl (hfinite b)) ?_ ?_ pbz l m).2
    · intro t q l m
      have h := hexp t q l m
      split_ifs at h ⊢ <;> exact h
    · exact hv
    · exact hκ
  simp only [betti, C, upZ, bas_id, τid, divc, R, character]
  simp only [hdb, hexponent] at hc
  with_reducible exact hc

/-- The center connection in a divisor direction includes the logarithmic derivative of the branch phase. -/
theorem finiteSlice_pole_center :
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
    ∀ (N : ℕ)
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
    let du : ℤ := if Even (r : ℤ) then -2 else -1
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
      (jc : Fin (r - 1))
      (cZ : Multiplicative Cur[cn.1] → R)
      (uZ : Fin (r - 1) → Fin (LZ + 1) → R)
      (mZ : Fin (r - 1) → (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1])),
    let bas_id := (quantumPoincareBasis cn.1 φZq).1.map (betti cn.1)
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
    let τid (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
      ∑ i, (((fun n w l m => (productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _)
          (fun β : D => β.val) enum.symm n l m) w) 0 (uZ jc i) l m) -
        if eZq i = 2 ∧ l = 0 ∧ m = 0 then
          ((fun n w l m => (productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _)
            (fun β : D => β.val) enum.symm n l m) w) 0 (uZ jc i) 0 0) else 0) • bas_id i
    ∀ [topR : TopologicalSpace R]
      (z a₀ : R) (Q : D → R) (β : {n : ℕ // 0 < n} → R)
      (hcoord : LaurentConeBulkCoordinatesOn du laur D (lat.1.2.2.2.comp D.subtype) wtD
        (fun n => degree (enum n).1 + 2 * (enum n).2) data R topR z a₀ Q β)
      (hz : z = (laurentConeBulkGenerators du laur D (lat.1.2.2.2.comp D.subtype) wtD
        (fun n => degree (enum n).1 + 2 * (enum n).2) data).1)
      (ops : LaurentConeBulkOperators R D (fun n => degree (enum n).1 + 2 * (enum n).2) z a₀ Q β)
      (gr : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr] [SupercommutativeAlgebra R gr]
      (U : ZMod 2 → Submodule ℂ R) [GradedAlgebra U] (F₀ : ℕ → Ideal R)
      (hact : IsActualConeBulkStructure data (@AlgEquiv.refl ℂ R _ _ _) gr U F₀),
    let upZ (δ : R →ₗ[ℂ] R) (y : Sing[cn.1]) (x : R ⊗[ℂ] Sing[cn.1]) : R ⊗[ℂ] Sing[cn.1] :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor Sing[cn.1] x +
        (mZ jc) ((1 : R) ⊗ₜ[ℂ] y + δ.rTensor Sing[cn.1]
          (∑ i, uZ jc i ⊗ₜ[ℂ] (quantumPoincareBasis cn.1 φZq).1 i)) x
    ∀ (E : InvertibleSheaf cn.1.scheme) (hE : IsAmple cn.1.scheme E)
      (B : Ord[cn.1] ≃ₗ[ℂ] Module.Dual ℂ Ord[cn.1])
      (cor : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List Ord[cn.1] →
        Module.Dual ℂ Ord[cn.1])
      (hBcor : OrdinaryFundamentalSolutionInputs cn.1 B cor)
      (v : R ⊗[ℂ] Sing[cn.1])
      (v_poly : Λ × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial Ord[cn.1])
      (hfinite : ∀ b : D,
        let bounded := fun d : effectiveNumericalCurveClasses cn.1.structureMap =>
          ∃ a : D, a.val = ((fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 d)).1 ∧
            wtD a ≤ wtD b
        {d | bounded d}.Finite)
      (hv : ∀ (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) (n : ℕ),
        (v_poly l m).coeff n = tensorCoefficient
          (DirectSum.congrLinearEquiv fun n =>
            (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) n).toLinearEquiv).toLinearMap
          (productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _) (fun β : D => β.val) enum.symm
            n l m)
          ((TensorProduct.comm ℂ Sing[cn.1] R).symm v))
      {Ξ : Type} (κ : Ξ → Sing[cn.1]) (χ : Ξ → D →+ ℂ) (w : Ξ → ℂ) (ξ : Ξ)
      (eta : Λ →+ ℂ) (heta : ∀ q : D, eta q.val = χ ξ q)
      (ρ : Λ × ℤ →+ ℂ) (hρ : ∀ p, ρ p = eta p.1 + (p.2 : ℂ) * w ξ)
      (a : ℂ) (ha : ρ (0,(s : ℤ)) = -a)
      (hκ : ∀ i, (quantumPoincareBasis cn.1 φZq).1.repr (κ ξ) i ≠ 0 → eZq i = 2)
      (hexp : ∀ (β : Multiplicative Cur[cn.1]) (n : ℕ) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
        C n l m (cZ β) =
          if n = 0 ∧ l = (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β.toAdd) ∧ m = 0
          then 1 else 0)
      (hufree : ∀ (i : Fin (LZ + 1)) (n : ℕ), n ≠ 0 → ∀ (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
        C n l m (uZ jc i) = 0)
      (hs : finiteSliceRegularProduct R gr U F₀ cn.1 φZq eZq hφZq cZ (uZ jc) (mZ jc))
      (hwt_pos : ∀ m : D, m ≠ 0 → 0 < wtD m)
      (hwt_fin : ∀ B : ℝ, {m : D | wtD m < B}.Finite),
    let character := fun dcur => Complex.exp (∑ l : {l : Fin (LZ + 1) // l ≠ 0 ∧ ((eZq l : ℤ) = 2)},
          (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose
            (divc l.1) (dcur : Cur[cn.1]).1 * C 0 0 0 (uZ jc l.1))
    ∀ (hb : ∀ i, ∃ z, bas_id i = DirectSum.of _ (eZq i) z)
      (hchar : ∀ dcur, character dcur = Complex.exp (hScalar r jc.val * ((ex.2.2 dcur).2 : ℂ)))
      (τ' : Λ × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Ord[cn.1])
      (ht : τ' = fun p q => τid p q + (if q = 0 then
        (if p = (0,-stride) then ((r-1 : ℕ) : ℂ) * lambdaPhase r jc.val else 0) •
          (1 : Ord[cn.1]) else 0))
      (pbz : ℕ) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      tensorCoefficient (betti cn.1).toLinearMap (C pbz l m)
          ((TensorProduct.comm ℂ Sing[cn.1] R).symm (upZ (ops.curveDerivation (χ ξ) (w ξ)) (κ ξ) v))
        = (divisorVPrime cn.1 (fun i => 2 - (degree i.1 : ℤ) - 2 * (i.2 : ℤ))
          (fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β))
          (fun dcur => Complex.exp (hScalar r jc.val * ((ex.2.2 dcur).2 : ℂ)))
          bas_id eZq B cor ρ (betti cn.1 (κ ξ)) τ' v_poly l m -
          (a * lambdaPhase r jc.val) • v_poly (l.1,l.2 + stride) m).coeff pbz := by
  intro X I _ _ r hr codimension g N b one degree P hP ω enum lat D Λ s stride du laur cn ex wtD data
    R C betti LZ φZq eZq hφZq hunitZq jc cZ uZ mZ bas_id divc τid topR z a₀ Q β hcoord hz ops gr _
    _ U _ F₀ hact upZ E hE B cor hBcor v v_poly hfinite hv Ξ κ χ w ξ eta heta ρ hρ a ha hκ hexp hufree hs hwt_pos hwt_fin character hb hchar τ' ht pbz l m
  have hdu : du < 0 := by
    show (if Even (r : ℤ) then -2 else -1) < 0
    split_ifs <;> norm_num
  have hwt_nonneg : ∀ β : D, 0 ≤ wtD β := by
    intro β
    by_cases hβ : β = 0
    · rw [hβ, map_zero]
    · exact (hwt_pos β hβ).le
  haveI : Finset.HasAntidiagonal D := by
    refine ⟨fun c => ((hwt_fin (wtD c + 1)).prod (hwt_fin (wtD c + 1))).toFinset.filter
      (fun p => p.1 + p.2 = c), ?_⟩
    intro c p
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, -⟩, h3⟩; exact h3
    · intro h3
      have hsum : wtD p.1 + wtD p.2 = wtD c := by rw [← map_add, h3]
      refine ⟨⟨?_, ?_⟩, h3⟩ <;> have hnn := hwt_nonneg p.1 <;> have hnn2 := hwt_nonneg p.2 <;>
        linarith
  let hdb : {a : ℕ // 0 < a} → ℕ := fun n => degree (enum n).1 + 2 * (enum n).2
  let hexponent : effectiveNumericalCurveClasses cn.1.structureMap → Λ × ℤ :=
    fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β)
  let θ := fun i => 2 - (hdb (enum.symm i) : ℤ)
  have hθeq : θ = (fun i => 2 - (degree i.1 : ℤ) - 2 * (i.2 : ℤ)) := by
    funext i
    simp only [θ, hdb, Equiv.apply_symm_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hphase : ρ (0,-stride) * (((r-1 : ℕ) : ℂ) * lambdaPhase r jc.val) =
      a * lambdaPhase r jc.val := by
    have hh : (s : ℂ) = (stride : ℂ) * ((r-1 : ℕ) : ℂ) := by
      exact_mod_cast (finiteSlice_stride r hr).2
    rw [hρ] at ha ⊢
    simp only [map_zero,zero_add,Int.cast_natCast,Int.cast_neg] at ha ⊢
    rw [hh] at ha
    rw [← neg_neg a, ← ha]
    ring
  have hu : bas_id 0 = 1 := by
    change DirectSum.congrLinearEquiv
      (fun n => (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) n).toLinearEquiv)
      ((quantumPoincareBasis cn.1 φZq).1 0) = _
    rw [quantumPoincareBasis_fst_zero_eq_of_unit cn.1 LZ φZq hunitZq, congrLinearEquiv_of,
      one_ordinaryCohomologyRing]
    exact congrArg (DirectSum.of _ 0) (cochainModelComparison_hom_one _)
  have hd : eZq 0 = 0 := by
    by_contra hne
    have h0 := basis_coord_eq_zero_of_deg_ne bas_id eZq hb
      (1 : Ord[cn.1]) 0
      ⟨TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint cn.1.over)),
        one_ordinaryCohomologyRing (ComplexPoint cn.1.over)⟩ 0 hne
    rw [← hu, Module.Basis.repr_self, Finsupp.single_eq_same] at h0
    exact one_ne_zero h0
  have he0 : ex.2.2 0 = 0 := (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1
  have hex : hexponent 0 = 0 := by simp [hexponent, he0]
  have hch : character 0 = 1 := by rw [hchar,he0]; simp
  have hpar := LaurentConeBulkOperators.parity_eq_sign_refl du hdu laur
    (lat.1.2.2.2.comp D.subtype) wtD data topR z a₀ Q β hcoord ops gr U F₀ hact
  have hc' := @finiteSlice_pole_unshifted X I _ _ r hr codimension g N b one degree P hP ω enum
    wtD data LZ φZq eZq hφZq hunitZq jc cZ uZ mZ topR z a₀ Q β hcoord hz ops gr _ _ U _ F₀ hact
    E hE B cor hBcor v v_poly hfinite hv Ξ κ χ w ξ eta heta ρ hρ a ha hκ hexp hufree hs hwt_pos hwt_fin pbz l m
  have hvp : (divisorVPrime cn.1 θ hexponent character bas_id eZq B cor ρ (betti cn.1 (κ ξ))
            τ' v_poly l m).coeff pbz =
        (divisorVPrime cn.1 θ hexponent character bas_id eZq B cor ρ (betti cn.1 (κ ξ))
            τid v_poly l m).coeff pbz +
        (ρ (0,-stride) * (((r-1 : ℕ) : ℂ) * lambdaPhase r jc.val)) •
          (v_poly (l - (0,-stride)) m).coeff pbz := by
    have hiso : (eqToIso (rfl : R = coneBulkCompletedAlgebra data)).toAlgEquiv =
        (@AlgEquiv.refl ℂ R _ _ _) := rfl
    have hreg := by
        refine @finiteSlice_pole_evaluated R hdb gr _ _ U _ F₀ cn.1 E hE LZ φZq eZq hφZq hunitZq
          cZ (uZ jc) (mZ jc) hs du hdu laur D _ _ (lat.1.2.2.2.comp D.subtype) wtD data
          hwt_pos hwt_fin topR rfl z a₀ Q β hcoord ?_ ops ?_ Λ (Fin N ×ₗ ℕ) _ _
          (fun β : D => β.val) (fun a b h => Subtype.ext h) (fun x y => rfl) enum.symm hexponent
          ?_ ?_ B cor hBcor Ξ κ χ w (enum ⟨1,by decide⟩) ξ eta heta ρ hρ
          ((TensorProduct.comm ℂ Sing[cn.1] R).symm v) v_poly (fun b => Or.inl (hfinite b)) ?_ hpar hκ hb hu hd hex ?_
          (-stride) (((r-1 : ℕ) : ℂ) * lambdaPhase r jc.val) τ' ?_ pbz l m
        · exact hz
        · exact hact
        · intro t q l m
          have h := hexp t q l m
          split_ifs at h ⊢ <;> exact h
        · exact hufree
        · exact hv
        · exact hch
        · rw [hiso, ht]
          funext p q
          refine congrArg₂ (· + ·) ?_ ?_
          · simp only [τid, bas_id, betti]
          · split_ifs <;> rfl
    simp only [θ, betti, C, bas_id, τid, divc, character, R]
    simp only [hiso, hdb, hexponent] at hreg
    with_reducible exact hreg
  have hl : l - (0,-stride) = (l.1,l.2+stride) := by ext <;> simp [sub_eq_add_neg]
  rw [hphase,hl] at hvp
  rw [hc', ← hθeq, ← funext hchar, Polynomial.coeff_sub, Polynomial.coeff_smul]
  exact (eq_sub_iff_add_eq.mpr hvp.symm)
end HodgeAtoms
