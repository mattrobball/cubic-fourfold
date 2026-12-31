module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_column_transport_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weight_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_blowup_derivatives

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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.zero_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.product_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.cochain_bases
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.inputs
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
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
attribute [local instance] MvPolynomial.gradedAlgebra
private theorem wordBulkBase_hv
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ J I Rₐ SG HG : Type} [AddCommMonoid M] [AddCommGroup Λ] [LinearOrder J]
    [AddCommGroup SG] [Module ℂ SG] [Ring HG] [Algebra ℂ HG]
    [Fintype I]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt d)
    : letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (eR : ↥(@coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt d data) ≃ₐ[ℂ] ↥(@coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt d data))
    (val : M → Λ) (hinj : Function.Injective val)
    (enum : {n : ℕ // 0 < n} ≃ J) (θt : J → ℤ)
    (hθ' : ∀ j, θt j = 2 - (d (enum.symm j) : ℤ))
    (bettiX : SG ≃ₗ[ℂ] HG) (basisX : I → SG)
    (e : Rₐ → ↥(@coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt d data)) (y : I → Rₐ)
    (v : Λ × ℤ → (J →₀ ℕ) → Polynomial HG)
    (hsupp : ∀ l m, l.1 ∉ Set.range val ∨ (∃ j, Odd (θt j) ∧ 1 < m j) → v l m = 0)
    (exponent : (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)}) → (J →₀ ℕ))
    (hexp : ∀ ν, exponent ν = ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1)
    (hread : ∀ (β : M) (ν : ({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)}) (nGen : ℕ) (k : ℤ),
      (v (val β, k) (exponent ν)).coeff nGen =
        bulkKoszulSign θt ((ν.2.sort (· ≤ ·)).map (fun i => enum.symm.symm i.val)).get •
          ∑ i, laur.presentation.coefficient nGen k
            (coneBulkCoefficient data β ν (eR (e (y i)))) • bettiX (basisX i))
    (C : ℕ → Λ × ℤ → (J →₀ ℕ) → (↥(@coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt d data) →ₗ[ℂ] ℂ))
    (hC : ∀ nGen l m x, C nGen l m x =
      productCoeffLinear laur data eR val enum.symm nGen l m x)
    (u : ↥(@coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt d data) ⊗[ℂ] SG)
    (hu : u = ∑ i, e (y i) ⊗ₜ[ℂ] basisX i),
    ∀ l m nGen, (v l m).coeff nGen =
      tensorCoefficient bettiX.toLinearMap (C nGen l m)
        ((TensorProduct.comm ℂ SG ↥(@coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt d data)).symm u) := by
  intro eR val hinj enum θt hθ' bettiX basisX e y v hsupp exponent hexp hread C hC u hu l m nGen
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have hcomm : (TensorProduct.comm ℂ SG ↥(coneBulkCompletedAlgebra data)).symm u =
      ∑ i, basisX i ⊗ₜ[ℂ] e (y i) := by
    rw [hu, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have hRHS : tensorCoefficient bettiX.toLinearMap (C nGen l m)
      ((TensorProduct.comm ℂ SG ↥(coneBulkCompletedAlgebra data)).symm u) =
      ∑ i, C nGen l m (e (y i)) • bettiX (basisX i) := by
    rw [hcomm, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensorCoefficient_tmul]
    simp only [LinearEquiv.coe_toLinearMap]
  rw [hRHS]
  by_cases hout : l.1 ∈ Set.range val
  · by_cases hr : ∃ j, Odd (θt j) ∧ 1 < m j
    · rw [hsupp l m (.inr hr), Polynomial.coeff_zero]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have hr' : ∃ j, Odd (2 - (d (enum.symm j) : ℤ)) ∧ 1 < m j := by
        obtain ⟨j, hj, hlt⟩ := hr
        exact ⟨j, by rw [hθ' j] at hj; exact hj, hlt⟩
      rw [hC, productCoeffLinear_apply,
        productCoeffFun_repeated laur data eR val enum.symm nGen l m (e (y i)) hr', zero_smul]
    · obtain ⟨ν, hν⟩ := (mem_range_enumerationExponent_iff d enum m).mpr (by
        intro i hi
        apply le_of_not_gt
        intro hgt
        apply hr
        refine ⟨enum i, ?_, hgt⟩
        rw [hθ' (enum i), Equiv.symm_apply_apply]
        obtain ⟨q, hq⟩ := hi
        exact ⟨-(q : ℤ), by omega⟩)
      rcases l with ⟨q, k⟩
      obtain ⟨β, rfl⟩ := (show q ∈ Set.range val from hout)
      subst m
      dsimp only
      rw [← hexp ν, hread β ν nGen k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsp := finiteSlice_signed_product_coefficient laur data eR val enum.symm hinj θt hθ'
        β ν nGen k (e (y i))
      simp only [Equiv.symm_symm] at hsp
      have hsign : bulkKoszulSign θt ((ν.2.sort (· ≤ ·)).map (fun i => enum i.val)).get = 1 ∨
          bulkKoszulSign θt ((ν.2.sort (· ≤ ·)).map (fun i => enum i.val)).get = -1 := by
        show ((-1 : ℤ) ^ _) = 1 ∨ ((-1 : ℤ) ^ _) = -1
        rcases Nat.even_or_odd _ with h | h
        · exact Or.inl h.neg_one_pow
        · exact Or.inr h.neg_one_pow
      rw [hC, hexp ν, hsp]
      simp only [Equiv.symm_symm]
      rcases hsign with hs | hs <;> rw [hs] <;>
        simp only [one_zsmul, neg_one_zsmul, neg_smul, neg_neg]
  · rw [hsupp l m (.inl hout), Polynomial.coeff_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [hC, productCoeffLinear_apply, productCoeffFun_eq]
    simp only [dite_eq_right hout, zero_smul]

private theorem wordBulkBase_primary_zero (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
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
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)) (one : Fin N) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g
        (fun a : Fin N ×ₗ ℕ => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        P.source.primary 0 0 = 0 := by
  intro b one degree hbdeg P hP
  exact (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N b one degree
    hbdeg P hP).1

private theorem wordBulkBase_hfinite
    {NX : Type} [AddCommGroup NX] {p : NX → Prop} {D : AddSubmonoid (NX × (Fin 3 → ℤ))}
    (sub1 : (NX × (Fin 3 → ℤ)) →+ (NX × (Fin 3 → ℤ)))
    (la : (NX × (Fin 3 → ℤ)) → (NX × (Fin 3 → ℤ)) × ℤ)
    (hla : ∀ l, (la l).1 = sub1 l)
    (ex1 : Subtype p → NX × (Fin 3 → ℤ))
    (hex1 : ∀ dc, (ex1 dc).1 = dc.val)
    (hmem : ∀ dc, sub1 (ex1 dc) ∈ D)
    (hf1 : ∀ l, (sub1 l).1 = l.1)
    {wtD : D →+ ℝ} (hwt_fin : ∀ B : ℝ, {m : D | wtD m < B}.Finite) :
    ∀ b : D, {dc : Subtype p | ∃ a : D, a.val = (la (ex1 dc)).1 ∧ wtD a ≤ wtD b}.Finite := by
  intro b
  have hinjD : Function.Injective (fun dc : Subtype p => (⟨sub1 (ex1 dc), hmem dc⟩ : D)) := by
    intro dc₁ dc₂ h12
    have h1 : (sub1 (ex1 dc₁)).1 = (sub1 (ex1 dc₂)).1 :=
      congrArg (fun a : D => a.val.1) h12
    rw [hf1, hf1, hex1, hex1] at h1
    exact Subtype.ext h1
  refine Set.Finite.of_finite_image ?_ hinjD.injOn
  refine (hwt_fin (wtD b + 1)).subset ?_
  rintro a ⟨dc, hdc, rfl⟩
  obtain ⟨a0, ha0, hle⟩ := hdc
  rw [hla] at ha0
  have heq : a0 = ⟨sub1 (ex1 dc), hmem dc⟩ := Subtype.ext ha0
  simp only [Set.mem_ofPred_eq]
  rw [← heq]
  linarith

/-- The base chart reads the bulk derivative of a single homogeneous word from the corresponding regular product. -/
theorem finiteSlice_word_bulk_base_derivatives :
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
            (enum : {n : ℕ // 0 < n} ≃ J),
              let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
              let degD := lat.1.2.2.2.comp D.subtype
              ∀ (wtD : D →+ ℝ)
                (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d = ⟨D, degD, wtD, data⟩ →
              let R := coneBulkCompletedAlgebra data
              let B := Pi.basisFun R K
              let EvenIndex := {n : {n : ℕ // 0 < n} // Even (d n)}
              let OddIndex := {n : {n : ℕ // 0 < n} // Odd (d n)}
              let Bulk := (EvenIndex →₀ ℕ) × Finset OddIndex
              let exponent (ν : Bulk) : J →₀ ℕ :=
                ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
                  ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1
              let sign (ν : Bulk) : ℤ :=
                let word := (ν.2.sort).map (fun n => enum n.val)
                bulkKoszulSign (bulk degree) word.get
              let coeff (x : R) (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) : ℂ :=
                laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)
                let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
                let laurent (l : Λ × ℤ) := l.1 ∈ D
                let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
                let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * du
                let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
                ∀ (maps : FourierProjectionMaps G
                  (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
                  (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (bulk degree))
                  (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (bulk degree)) r),
                  CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
                    let K₀ := IX ⊕ (Fin (r - 1) × IZ)
                    let ι₀ : K₀ ≃ K := Equiv.sumCongr (Equiv.refl _)
                      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
                        invFun := fun q => (q.2.1, ⟨q.1, q.2.2⟩)
                        left_inv := fun _ => rfl
                        right_inv := fun _ => rfl }
                    let βT := bXt.reindex ι₀.symm
                    let deg (i : K₀) := columnDegree (ι₀ i)
                    let tower (w : ℤ) := TauCeti.ModuleTower.quotients (R := ℂ)
                      (M := G.1 w) (G.2.1 w) (G.2.2 w)
                    let embed (w : ℤ) : G.1 w →ₗ[ℂ] (tower w).lim :=
                      TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
                    ∀ (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
                      (∀ d v, ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω,
                        let p (δ : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : J →₀ ℕ) :=
                          if δ = 0 ∧ m = 0 then
                            Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
                          else 0
                        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree d p R ∧
                          (word d v).val = masterShiftedFourierWord X I r hr codimension g ω 0 0 R) →
                    let basepoint (i : K₀) := embed (deg i) (word (deg i) ((column (ι₀ i)) (deg i)))
                    let sourceGenerators := laurentConeBulkGenerators du laur D degD wtD d data
                    letI : CommRing laur.1 := laur.2.1
                    letI : Algebra ℂ laur.1 := laur.2.2.1
                    ∀ [topR : TopologicalSpace R],
                      LaurentConeBulkCoordinatesOn du laur D degD wtD d data R topR
                        sourceGenerators.1 sourceGenerators.2.1 sourceGenerators.2.2.1 sourceGenerators.2.2.2 →
                    ∀
                      (ops : LaurentConeBulkOperators R D d sourceGenerators.1 sourceGenerators.2.1
                        sourceGenerators.2.2.1 sourceGenerators.2.2.2)
                      (gr : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr]
                      [SupercommutativeAlgebra R gr] (U : ZMod 2 → Submodule ℂ R)
                      [GradedAlgebra U] (F₀ : ℕ → Ideal R),
                      IsActualConeBulkStructure data (@AlgEquiv.refl ℂ ↥R _ _ _) gr U F₀ →
  let C := productCoeffLinear laur data (@AlgEquiv.refl ℂ ↥R _ _ _) (fun β : D => β.val) enum.symm
  let z := sourceGenerators.1
  let Ξ₀ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  let basisX (i : IX) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n :=
    DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) q)) i.1
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) i.1).inv.hom (bX i.1 i.2))
  let basisZ (i : IZ) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n :=
    DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)) i.1
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom (bZ i.1 i.2)))
  let basisT (k : K) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Xt.over)) n :=
    DFinsupp.mapRange
      (fun q x => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Xt.over)) q).inv.hom x)
      (fun _ => map_zero _) (bXt k)
  let g₀ := masterDegenerationGeometryStandard g
  let w4 := divisorChild4Weights X I r hr codimension g₀ g
  let χ (ξ : Ξ₀) := (w4.1 ξ).comp lat.2.1.1.subtype
  let kir := equivariantRestrictionMaps g h cn.2.2.2.2.2.2.2.2.2.2.2.2 r hr
  let betti (Y : SmoothProjectiveComplexVariety) : Sing[Y] ≃ₗ[ℂ] Ord[Y] :=
    DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
  let κX (ξ : Ξ₀) : Sing[X] := (betti X).symm (DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) ξ))
  let κT (ξ : Ξ₀) : Sing[Xt] := (betti Xt).symm (DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) ξ))
  let κZ (ξ : Ξ₀) : Sing[cn.1] := (betti cn.1).symm (DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 ξ))
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
  let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
  let curve (Y : SmoothProjectiveComplexVariety) (exp : Cur[Y] → Λ × ℤ)
      (c : Multiplicative Cur[Y] → R) : Prop :=
    ∀ β n l m, C n l m (c β) = if n = 0 ∧ l = exp β.toAdd ∧ m = 0 then 1 else 0
  let reg (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ x, φ i = DirectSum.of _ (e i) x)
      (c : Multiplicative Cur[Y] → R) (u : Fin (L + 1) → R)
      (star : (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y])) : Prop :=
    finiteSliceRegularProduct R gr U F₀ Y φ e hφ c u star ∧
      ∀ i n, n ≠ 0 → ∀ l m, C n l m (u i) = 0
  let point (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (u : Fin (L + 1) → R) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) :=
    ∑ i, C 0 l m (u i) • betti Y ((quantumPoincareBasis Y φ).1 i)
  let up (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (u : Fin (L + 1) → R) (star : (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]))
      (δ : R →ₗ[ℂ] R) (y : Sing[Y]) (x : R ⊗[ℂ] Sing[Y]) :=
    ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor Sing[Y] x +
      star ((1 : R) ⊗ₜ[ℂ] y + δ.rTensor Sing[Y]
        (∑ i, u i ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 i)) x
  ∀ (LX : ℕ)
      (φXq : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
      (eXq : Fin (LX + 1) → ℕ)
      (hφXq : ∀ i, ∃ a, φXq i = DirectSum.of _ (eXq i) a)
      (hunitXq : φXq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint X.over))))
    (cX : Multiplicative Cur[X] → R) (uX : Fin (LX + 1) → R)
    (mX : (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X])),
    curve X (fun β => la (ex.1 β)) cX →
    reg X φXq eXq hφXq cX uX mX →
    FourierCoefficientReindex la P.source.primary (point X φXq uX) →
    ∀ (Rₐ : Type) (e : Rₐ → R) (cf : D → Bulk → Rₐ → laur.carrier),
      (∀ β ν x, coneBulkCoefficient data β ν (e x) = cf β ν x) →
                    ∀ (inp : K₀) (y : K₀ → Rₐ),
                      (∀ (i : IX) (β : D) ν z k, laur.presentation.coefficient z k (cf β ν (y (.inl i))) =
                        sign ν • (bX i.1).repr
                          (((maps.base _ (basepoint inp)).val (β.val, k) (exponent ν)).coeff z i.1) i.2) →
    let u := ∑ i, e (y (.inl i)) ⊗ₜ[ℂ] basisX i
    let incl (l : Λ) : Λ × ℤ := (l,0)
    let qvar : Λ := (0, ![0,1,-1])
    let θ := bulk degree
    ∀ (n : {k : ℕ // 0 < k}) (w : ℤ) (q : (tower w).lim),
    let a := enum n;
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs X B cor →
            ∀ τ, FourierCoefficientReindex la P.source.primary τ →
              (maps.base w q).val =
                bulkVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) c deg B cor τ
                  (maps.base _ (basepoint inp)).val a) →
        (∀ p : ↥D × Bulk × ℕ × ℤ, tensorCoefficient (betti X).toLinearMap (C p.2.2.1 (p.1.val,p.2.2.2) (exponent p.2.1))
          ((TensorProduct.comm ℂ Sing[X] R).symm (up X φXq uX mX (ops.bulkDerivative n) 0 u)) =
          ((maps.base w q).val (p.1.val,p.2.2.2) (exponent p.2.1)).coeff p.2.2.1) := by
  intro X I hIsInt hSmooth r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N fintX fintZ instK orderK
  intro lF lA lH lJ bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn
    HX HT HC HZ toCenter φX φZ c
  intro columnDegree column hcl1 hcl2 hvl hvr
  intro parity b one degree hb1 hbdeg P hP bXt hbXt ω enum
  intro d degD wtD data heq
  intro R B EvenIndex OddIndex Bulk exponent sign coeffFn chamber laurent chamberDegree
    laurentDegree G
  intro maps hmaps
  intro K₀ ι₀ βT degK tower embed
  intro word hword
  intro basepoint sourceGenerators topR hcoord
  intro ops gr grInst superInst U uInst F₀ hact
  intro C z Ξ₀ basisX basisZ basisT g₀ w4 χ kir betti κX κT κZ ex la scale curve reg point up
  intro LX φXq eXq hφXq hunitXq cX uX mX hcurve hreg hreindex
  intro Rₐ e cf ecf inp y hinp
  intro u incl qvar θt
  intro n w q a hderiv
  intro p
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  have hdu : du < 0 := by
    dsimp only [du]
    split_ifs <;> norm_num
  have hwb := BlowupCoefficientRings.blowupTargetCompletion_weight_bounds ℂ X.over I r hr
    codimension _ g ω d
  have hwt_pos : ∀ β : D, β ≠ 0 → 0 < wtD β := by
    have h := hwb.1
    rw [heq] at h
    exact h
  have hwt_fin : ∀ B : ℝ, {β : D | wtD β < B}.Finite := by
    have h := hwb.2
    rw [heq] at h
    exact h
  haveI : Finset.HasAntidiagonal D :=
    (nonempty_hasAntidiagonal_of_weight wtD hwt_pos hwt_fin).some
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have hbettiX : ∀ (q : ℕ)
      (x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) q),
      betti X (DirectSum.of _ q x) = DirectSum.of _ q
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) q).hom x) :=
    fun q x => congrLinearEquiv_of
      (fun n => (cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) n).toLinearEquiv) q x
  obtain ⟨E, hE, Bc, cor, hIn, hbasdeg'⟩ :=
    fundamental_solution_inputs_assembly φXq eXq hφXq (betti X) hbettiX
  have hE' : IsAmple X.scheme E := hE
  let bas₀ := (quantumPoincareBasis X φXq).1
  let bas : Module.Basis (Fin (LX + 1)) ℂ HX := bas₀.map (betti X)
  have hbas_apply : ∀ i, bas i = betti X (bas₀ i) := fun i => rfl
  have hbasdeg : ∀ i, ∃ e, bas i = DirectSum.of _ (eXq i) e := hbasdeg'
  have hinjla : Function.Injective la :=
    (comparison_column_transport_coordinates X I r hr codimension g ω h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      ⟨b, degree, hbdeg⟩).2.2.1
  have hpoint0 : point X φXq uX 0 0 = 0 := by
    have hla0 : la 0 = 0 := Prod.ext (map_zero _) (map_zero _)
    have h1 : point X φXq uX 0 0 = P.source.primary 0 0 := by
      rw [← hla0]
      exact fourierCoefficientReindex_apply_of_injective hreindex hinjla 0 0
    rw [h1]
    exact wordBulkBase_primary_zero X I r hr codimension g ω N b one degree hbdeg P hP
  have hθeq : (fun j => 2 - ((d (enum.symm j) : ℕ) : ℤ)) = θt := by
    funext j
    show 2 - ((degree (enum (enum.symm j)).1 + 2 * (enum (enum.symm j)).2 : ℕ) : ℤ) =
      2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ)
    rw [Equiv.apply_symm_apply]
    push_cast
    ring
  have hinj : Function.Injective (fun β : D => β.val) := by
    intro β c hβc
    exact Subtype.ext hβc
  have hvadd : ∀ x y : D, (fun β : D => β.val) (x + y) =
      (fun β : D => β.val) x + (fun β : D => β.val) y := by
    intro x y
    rfl
  have hbX : ∀ i : IX, betti X (basisX i) = DirectSum.of _ i.1 (bX i.1 i.2) :=
    fun i => (finiteSlice_cochain_bases X).2.1 i.1 (bX i.1 i.2)
  have hsupp : ∀ l m, l.1 ∉ Set.range (fun β : D => β.val) ∨ (∃ j, Odd (θt j) ∧ 1 < m j) →
      (maps.base _ (basepoint inp)).val l m = 0 := by
    intro l m hl
    refine (mem_fourierTargetPositivePiece_iff.mp (maps.base _ (basepoint inp)).property).1 l m ?_
    rcases hl with h | h
    · left
      intro hmem
      exact h ⟨⟨l.1, hmem⟩, rfl⟩
    · right
      exact h
  let eR : ↥R ≃ₐ[ℂ] ↥R := @AlgEquiv.refl ℂ ↥R _ _ _
  have heRapply : ∀ z : ↥R, eR z = z := fun z => rfl
  have hread : ∀ (β : D) (ν : Bulk) (nGen : ℕ) (k : ℤ),
      ((maps.base _ (basepoint inp)).val (β.val, k) (exponent ν)).coeff nGen =
        bulkKoszulSign θt ((ν.2.sort (· ≤ ·)).map (fun i => enum.symm.symm i.val)).get •
          ∑ i, laur.presentation.coefficient nGen k
            (coneBulkCoefficient data β ν (eR (e (y (.inl i))))) • betti X (basisX i) := by
    intro β ν nGen k
    have hexpand : ∀ y0 : ⨁ q : ℕ, Hℂ (TopCat.of (ComplexPoint X.over)) q, y0 =
        ∑ i : (Σ q, ιX q), (bX i.1).repr (y0 i.1) i.2 • DirectSum.of _ i.1 (bX i.1 i.2) := by
      intro y0
      conv_lhs => rw [← (DFinsupp.basis (fun q => bX q)).sum_repr y0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [DFinsupp.basis_repr, DFinsupp.basis_apply]
      rfl
    have hsigndef : sign ν =
        bulkKoszulSign θt ((ν.2.sort (· ≤ ·)).map (fun i => enum.symm.symm i.val)).get := rfl
    rw [← hsigndef]
    simp only [heRapply]
    have hcoeff : ∀ i : (Σ q, ιX q), laur.presentation.coefficient nGen k
        (coneBulkCoefficient data β ν (e (y (.inl i)))) =
        sign ν • (bX i.1).repr
          (((maps.base _ (basepoint inp)).val (β.val, k) (exponent ν)).coeff nGen i.1) i.2 := by
      intro i
      rw [ecf β ν (y (.inl i))]
      exact hinp i β ν nGen k
    have hsigncases : sign ν = 1 ∨ sign ν = -1 := by
      rw [hsigndef]
      show ((-1 : ℤ) ^ _) = 1 ∨ ((-1 : ℤ) ^ _) = -1
      rcases Nat.even_or_odd _ with h | h
      · exact Or.inl h.neg_one_pow
      · exact Or.inr h.neg_one_pow
    rw [hexpand (((maps.base _ (basepoint inp)).val (β.val, k) (exponent ν)).coeff nGen)]
    rcases hsigncases with hs | hs
    · rw [hs, one_zsmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoeff i, hbX i, hs]
      simp only [one_zsmul]
    · rw [hs, neg_one_zsmul, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hcoeff i, hbX i, hs]
      simp only [neg_smul, one_zsmul, add_neg_cancel]
  have hθ' : ∀ j, θt j = 2 - (d (enum.symm j) : ℤ) := fun j => (congrFun hθeq j).symm
  have hv : ∀ l m nGen, ((maps.base _ (basepoint inp)).val l m).coeff nGen =
      tensorCoefficient (betti X).toLinearMap (C nGen l m)
        ((TensorProduct.comm ℂ Sing[X] R).symm u) := by
    refine wordBulkBase_hv laur data eR (fun β : D => β.val) hinj enum θt hθ' (betti X) basisX e
      (fun i => y (.inl i)) (maps.base _ (basepoint inp)).val hsupp exponent (fun ν => rfl) ?_
      C (fun nGen l m x => rfl) u rfl
    convert hread using 2 <;> rfl
  have hf1 : ∀ l : Λ, (sub.1 l).1 = l.1 := by
    intro l
    have h := (blowupSubstitutionCoordinates_apply NX s l).1
    have h2 := congrArg Prod.fst h
    exact h2
  have hex1 : ∀ dc : effectiveNumericalCurveClasses X.structureMap, (ex.1 dc).1 = dc.val := by
    intro dc
    have h := masterFourierNovikovExponents_fst_apply X I r hr codimension g dc
    have h3 := congrArg Prod.fst h
    exact h3
  have hfinite : ∀ b : D,
      {dc : effectiveNumericalCurveClasses X.structureMap |
        ∃ a : D, a.val = (la (ex.1 dc)).1 ∧ wtD a ≤ wtD b}.Finite := by
    intro b
    exact wordBulkBase_hfinite sub.1 la (fun l => rfl) ex.1 hex1
      (fun dc => blowupSubstitution_fst_mem_qw_of_mem_cx X I r hr codimension g s (ex.1 dc)
        ((masterFourierNovikovExponents_mem_cones X I r hr codimension g).1 dc))
      hf1 hwt_fin b
  have h2 := hderiv bas eXq hbasdeg Bc cor hIn (point X φXq uX) hreindex
  have hid := finiteSlice_regular_bulk_zero (hunit := hunitXq) d hdu laur data hwt_pos hwt_fin
    gr U F₀ E hE' cX uX mX hreg.1 z sourceGenerators.2.1
    sourceGenerators.2.2.1 sourceGenerators.2.2.2 hcoord rfl ops hact
    Subtype.val Subtype.val_injective (fun _ _ => rfl) enum.symm
    (fun dd => la (ex.1 dd)) hpoint0
    (fun β n l m => (hcurve β n l m).trans (by congr 1 <;> exact Subsingleton.elim _ _))
    hreg.2 Bc cor hIn (fun _ => (0 : Sing[X]))
    (fun _ => (0 : D →+ ℂ)) (fun _ => (0 : ℂ)) (enum n) Unit.unit 0
    (fun _ => rfl) 0 (fun _ => by simp) u (maps.base _ (basepoint inp)).val
    (fun b => Or.inl (hfinite b)) hv (by intro i hi; simp at hi)
  have h1 := hid p.2.2.1 (p.1.val, p.2.2.2) (exponent p.2.1)
  rw [hθeq, Equiv.symm_apply_apply] at h1
  exact h1.trans (congrArg (fun g => (g (p.1.val, p.2.2.2) (exponent p.2.1)).coeff
    p.2.2.1) h2.symm)

end HodgeAtoms
