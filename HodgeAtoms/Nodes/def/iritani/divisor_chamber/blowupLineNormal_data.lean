module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_solution
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.classes
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.twist_congr_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.exceptional_line_twist_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_rank_trivial
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Tactic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open AlgebraicTopology QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

/-- The weight-one Euler polynomial, Chern class and curve degree of a
Cartier ideal line, expressed using the opposite class of the exceptional divisor. -/
theorem blowupLineNormal_data (X : SmoothProjectiveComplexVariety)
    [SecondCountableTopology (ComplexPoint X.over)]
    [SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom]
    (L : InvertibleSheaf X.scheme) :
    let E := (InvertibleSheaf.toFiniteLocallyFree X.scheme).obj L
    let D : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
      DirectSum.of _ 2 (algebraicLineBundleComplexFirstChern X.over L)
    gradedBundleEquivariantEulerClass X {1} (fun _ => E) =
      LaurentPolynomial.T 1 - LaurentPolynomial.C D ∧
    DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint X.over)))
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2
        ((integralCoefficientMap (TopCat.of (ComplexPoint X.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X.over)) 2).hom
            (algebraicLineBundleFirstChernClass X.over (TopologicalSpace.dim X.over.left) E.det)))) =
        -D ∧
    ∀ d : effectiveNumericalCurveClasses X.structureMap,
      degreeOnNumericalQuotient X.over.hom E.det d.val =
        -degreeOnNumericalQuotient X.over.hom L.dual d.val := by
  classical
  intro E D
  let B := (InvertibleSheaf.toFixedRankOne X.scheme).obj L
  have hB : B.obj = E := InvertibleSheaf.toFixedRankOne_obj_obj X.scheme L
  let e₁ := (FiniteLocallyFreeSheaf.determinantOneIso X.scheme).app B
  let e₂ := FiniteLocallyFreeSheaf.detIsoDeterminant B
  let i := InvertibleSheaf.toFiniteLocallyFree X.scheme
  let e : E.det ≅ L := i.preimageIso
    (i.mapIso ((eqToIso (congrArg FiniteLocallyFreeSheaf.det hB.symm)) ≪≫ e₂) ≪≫
      e₁ ≪≫ eqToIso hB)
  refine ⟨?_, ?_, ?_⟩
  · let r := E.rank (genericPoint X.scheme)
    have hr : r = 1 := by
      have h := (FiniteLocallyFreeSheaf.isConstantRank_iff E _).mp
        (exists_isConstantRank X E).choose_spec (genericPoint X.scheme)
      rw [← bundleRank_def] at h
      exact h.trans (bundleRank_toFiniteLocallyFree X L)
    obtain ⟨f,hc,hch⟩ := bundle_chern_evaluation X E
    have hpoly : ∀ n : ℕ, n = 1 →
        PowerSeries.coeff 1 (TauCeti.chernSeries (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ)) =
          (TauCeti.chernCharacterPolynomial n 1).map (algebraMap ℚ ℂ) := by
      rintro _ rfl
      rw [TauCeti.chernCharacterPolynomial_one_right 0,MvPolynomial.map_X]
      exact TauCeti.coeff_succ_chernSeries MvPolynomial.X (0 : Fin 1)
    have hc1 := hc 1
    rw [hpoly _ hr,← hch] at hc1
    rw [bundleChernCharacter_toFiniteLocallyFree] at hc1
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] at hc1
    have hc0 := hc 0
    rw [TauCeti.coeff_chernSeries, ite_eq_left rfl, map_one] at hc0
    rw [gradedBundleEquivariantEulerClass_singleton_one]
    have hsum : Finset.range (r + 1) = Finset.range 2 := by rw [hr]
    have h0 : (r - 0 : ℕ) = 1 := by omega
    have h1 : (r - 1 : ℕ) = 0 := by omega
    unfold r at hsum h0 h1
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    erw [hc0, hc1]
    simp only [h0, h1, Nat.cast_one, Nat.cast_zero, Int.cast_one, one_pow, one_smul, map_one,
      one_mul, LaurentPolynomial.T_zero, mul_one, map_neg, sub_eq_add_neg]
    try rfl
  · have hi : Nonempty (E.det.obj ≅ L.obj) :=
      ⟨(Scheme.Modules.isFiniteLocallyFree X.scheme).ι.mapIso (i.mapIso e)⟩
    let d := TopologicalSpace.dim X.over.left
    let spaceX := TopCat.of (ComplexPoint X.over)
    have hc : complexIntegralClass spaceX 2 (algebraicLineBundleFirstChernClass X.over d L) =
        rationalToComplexCohomology spaceX 2 ((integralCoefficientMap spaceX 2).hom
          ((cochainModelComparison ℤ spaceX 2).hom
            (algebraicLineBundleFirstChernClass X.over d L))) := by
      erw [complexIntegralClass_eq, rationalToComplexCohomology_apply]
    rw [complexIntegralClass_algebraicLineBundleFirstChernClass X.over d L] at hc
    unfold D
    erw [algebraicLineBundleFirstChernClass_of_iso X.over _ hi, DirectSum.map_of, ← hc, map_neg]
  · intro d
    rw [(numericalDegreeTensorAdditive X.over.hom).2.1 _ _ ⟨e⟩,
      (numericalDegreeTensorAdditive X.over.hom).2.2.1 L, neg_neg]

end HodgeAtoms
