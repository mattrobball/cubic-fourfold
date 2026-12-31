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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_center_reading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weight_energy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_center_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_center_tau_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_center_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.cochain_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_center_hfinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.center_divisor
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
/-- The center Fourier normalization identifies the corrected divisor derivative with the cochain connection. -/
theorem finiteSlice_pole_connection :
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
    let generators := laurentConeBulkGenerators du laur D (lat.1.2.2.2.comp D.subtype) wtD
      (fun n => degree (enum n).1 + 2 * (enum n).2) data
    let z := generators.1
    let a₀ := generators.2.1
    let Q := generators.2.2.1
    let β := generators.2.2.2
    ∀ [topR : TopologicalSpace R]
      (hcoord : LaurentConeBulkCoordinatesOn du laur D (lat.1.2.2.2.comp D.subtype) wtD
        (fun n => degree (enum n).1 + 2 * (enum n).2) data R topR z a₀ Q β)
      (ops : LaurentConeBulkOperators R D (fun n => degree (enum n).1 + 2 * (enum n).2) z a₀ Q β)
      (gr : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr] [SupercommutativeAlgebra R gr]
      (U : ZMod 2 → Submodule ℂ R) [GradedAlgebra U] (F₀ : ℕ → Ideal R)
      (hact : IsActualConeBulkStructure data (@AlgEquiv.refl ℂ R _ _ _) gr U F₀),
    let upZ (δ : R →ₗ[ℂ] R) (y : Sing[cn.1]) (x : R ⊗[ℂ] Sing[cn.1]) : R ⊗[ℂ] Sing[cn.1] :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor Sing[cn.1] x +
        (mZ jc) ((1 : R) ⊗ₜ[ℂ] y + δ.rTensor Sing[cn.1]
          (∑ i, uZ jc i ⊗ₜ[ℂ] (quantumPoincareBasis cn.1 φZq).1 i)) x
    ∀ (hreindex : ∀ j : Fin (r - 1), FourierCoefficientReindex (fun l : Λ × ℤ => (l.1, stride * l.2))
        (P.center j).primary (fun l m => pointZ j l m - shift j l m))
      (v : R ⊗[ℂ] Sing[cn.1])
      (v_poly : Λ × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial Ord[cn.1])
      (hv : ∀ (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) (n : ℕ),
        (v_poly l m).coeff n = tensorCoefficient
          (DirectSum.congrLinearEquiv fun n =>
            (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) n).toLinearEquiv).toLinearMap
          (productCoeffLinear laur data (@AlgEquiv.refl ℂ R _ _ _) (fun β : D => β.val) enum.symm
            n l m)
          ((TensorProduct.comm ℂ Sing[cn.1] R).symm v))
      (hexp : ∀ (β : Multiplicative Cur[cn.1]) (n : ℕ) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
        C n l m (cZ β) =
          if n = 0 ∧ l = (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β.toAdd) ∧ m = 0
          then 1 else 0)
      (hufree : ∀ (i : Fin (LZ + 1)) (n : ℕ), n ≠ 0 → ∀ (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
        C n l m (uZ jc i) = 0)
      (hs : finiteSliceRegularProduct R gr U F₀ cn.1 φZq eZq hφZq cZ (uZ jc) (mZ jc))
      (hwt_pos : ∀ m : D, m ≠ 0 → 0 < wtD m)
      (hwt_fin : ∀ B : ℝ, {m : D | wtD m < B}.Finite),
    ∀ {Ξ : Type} (κ : Ξ → Sing[cn.1]) (χ : Ξ → D →+ ℂ) (w : Ξ → ℂ) (ξ : Ξ)
      (eta : Λ →+ ℂ) (heta : ∀ q : D, eta q.val = χ ξ q)
      (ρ : Λ × ℤ →+ ℂ) (hρ : ∀ p, ρ p = eta p.1 + (p.2 : ℂ) * w ξ)
      (a : ℂ) (ha : ρ (0,(s : ℤ)) = -a)
      (hκ : ∀ i, (quantumPoincareBasis cn.1 φZq).1.repr (κ ξ) i ≠ 0 → eZq i = 2)
      (pbz : ℕ) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ)
      (out : Polynomial Ord[cn.1]),
      (∀ (hdeg : ∀ i, ∃ e, bas_id i = DirectSum.of _ (eZq i) e)
        B cor, OrdinaryFundamentalSolutionInputs cn.1 B cor →
        out = divisorVPrime cn.1 (fun a => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))
          (fun β => (fun l : Λ × ℤ => (l.1, stride * l.2)) (ex.2.2 β))
          (fun dcur => Complex.exp (hScalar r jc.val * ((ex.2.2 dcur).2 : ℂ)))
          bas_id eZq B cor ρ (betti cn.1 (κ ξ)) (fun l m => pointZ jc l m - shift jc l m)
            v_poly l m - (a * lambdaPhase r jc.val) • v_poly (l.1,l.2+stride) m) →
      tensorCoefficient (betti cn.1).toLinearMap (C pbz l m)
          ((TensorProduct.comm ℂ Sing[cn.1] R).symm (upZ (ops.curveDerivation (χ ξ) (w ξ)) (κ ξ) v))
        = out.coeff pbz := by
  intro X I _ _ r hr codimension g ιZ bZ N b one degree P hP ω enum lat D Λ s stride du laur cn ex wtD data
    R C betti LZ φZq eZq hφZq hunitZq jc cZ uZ mZ bas_id shift pointZ generators z a₀ Q β topR hcoord ops gr _
    _ U _ F₀ hact upZ hreindex v v_poly hv hexp hufree hs hwt_pos hwt_fin
    Ξ κ χ w ξ eta heta ρ hρ a ha hκ pbz l m out hout
  have hexB := exists_ordinaryFundamentalSolutionInputs cn.1
    (φZq.map (DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℚ (TopCat.of (ComplexPoint cn.1.over)) n).toLinearEquiv))
  let B := Classical.choose hexB
  let cor := Classical.choose (Classical.choose_spec hexB)
  have hBcor : OrdinaryFundamentalSolutionInputs cn.1 B cor :=
    Classical.choose_spec (Classical.choose_spec hexB)
  have hexistsE : ∃ E : InvertibleSheaf cn.1.scheme, IsAmple cn.1.scheme E := by
    letI : AlgebraicGeometry.IsIntegral cn.1.over.left := cn.1.isIntegral
    letI : AlgebraicGeometry.IsProjective cn.1.over.hom := cn.1.projective
    obtain ⟨E, hE⟩ := Stack.exists_ample_invertibleSheaf_of_smooth_projective cn.1.over
      (TopologicalSpace.dim cn.1.over.left)
    exact ⟨E, hE⟩
  let E := Classical.choose hexistsE
  have hE := Classical.choose_spec hexistsE
  have haux := @finiteSlice_word_bulk_center_tau_character X I _ _ r hr codimension g ιZ bZ N b one
    degree P hP ω enum wtD data LZ φZq eZq hφZq hunitZq uZ hreindex B cor hBcor
    v_poly
  have hid := @finiteSlice_pole_center X I _ _ r hr codimension g N b one degree
    P hP ω enum wtD data LZ φZq eZq hφZq hunitZq jc cZ uZ mZ topR
    z a₀ Q β hcoord rfl ops gr _ _ U _ F₀ hact E hE B cor hBcor v v_poly
    (finiteSlice_word_bulk_center_hfinite_aux X I r hr codimension g wtD hwt_fin)
    hv Ξ κ χ w ξ eta heta ρ hρ a ha hκ hexp hufree hs hwt_pos hwt_fin haux.1
    (haux.2.2.2.2.1 jc) (fun l m => pointZ jc l m - shift jc l m) (haux.2.2.2.2.2.1 jc)
    pbz l m
  rw [hout haux.1 B cor hBcor]
  exact hid
end HodgeAtoms
