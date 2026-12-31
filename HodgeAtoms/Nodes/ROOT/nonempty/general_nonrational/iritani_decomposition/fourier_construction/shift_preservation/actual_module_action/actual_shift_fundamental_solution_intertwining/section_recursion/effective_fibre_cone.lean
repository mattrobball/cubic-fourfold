module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.infinity_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_cartier
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.numerical_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree

import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.contracted_of_pushforward_single_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_sub_nonneg_induction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_endpoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_degree_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_ideal
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "P1" => ProjectiveSpace (Fin 2) S

/-- If the `X`-components of the ordinary coordinates of two effective classes of the
master blowup sum to zero, then the first `X`-component is zero, and its two divisor
exponents satisfy `0 ≤ a` and `0 ≤ a + b`: the first exponent is the degree of the
pullback of `O(1)` from the projective-line factor, which is nef, and `a + b` is the
degree of `O(1)` minus the exceptional divisor. Compare the exceptional ideal with
the ideal over zero off that fibre, and use an affine neighbourhood on the fibre. -/
@[blueprint "HodgeAtoms.masterEffectiveOrdinaryCoordinate_fibre_cone"]
theorem masterEffectiveOrdinaryCoordinate_fibre_cone
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d₁ d₂ : D[X, I])
    (h : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁).val.1 +
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₂).val.1 = 0) :
    let v := (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁).val
    v.1 = 0 ∧ 0 ≤ v.2 0 ∧ 0 ≤ v.2 0 + v.2 1 := by
  haveI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  haveI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  haveI : IsProper (fst X.over Pline).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  haveI : IsProper (X.over ⊗ Pline).hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  haveI : IsProper (masterBlowupCentre X.over I).blowUpπ :=
    IsProper.of_comp (masterBlowupCentre X.over I).blowUpπ (X.over ⊗ Pline).hom
  have hcoord : (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1 =
      (blowupCurveCoordinateHomomorphism ℂ X.over I r hr hcodim _ g).1 :=
    (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).1
  set δ₁ := masterBlowupCurveEquiv X.over I d₁.val with hδ₁def
  set δ₂ := masterBlowupCurveEquiv X.over I d₂.val with hδ₂def
  have hδ₁eff : δ₁ ∈ effectiveNumericalCurveClasses
      ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowupCurveEquiv_mem_effective X.over I d₁.property
  have hδ₂eff : δ₂ ∈ effectiveNumericalCurveClasses
      ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowupCurveEquiv_mem_effective X.over I d₂.property
  have hv₁ : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁).val =
      (blowupCurveCoordinateHomomorphism ℂ X.over I r hr hcodim _ g).1 δ₁ := by
    rw [masterEffectiveOrdinaryCoordinate_val, hcoord]
  have hv₂ : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₂).val =
      (blowupCurveCoordinateHomomorphism ℂ X.over I r hr hcodim _ g).1 δ₂ := by
    rw [masterEffectiveOrdinaryCoordinate_val, hcoord]
  have happ₁ := blowupCurveCoordinateHomomorphism_apply ℂ X.over I r hr hcodim _ g δ₁
  have happ₂ := blowupCurveCoordinateHomomorphism_apply ℂ X.over I r hr hcodim _ g δ₂
  have hn₁eff : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁).val.1 ∈
      effectiveNumericalCurveClasses X.structureMap := by
    rw [hv₁, happ₁]
    simp only [AddMonoidHom.comp_apply]
    exact SourceMapInjective.properPushforward_mem_effective (fst X.over Pline).left
      (Over.w (fst X.over Pline))
      (SourceMapInjective.properPushforward_mem_effective (masterBlowupCentre X.over I).blowUpπ rfl
        hδ₁eff)
  have hn₂eff : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₂).val.1 ∈
      effectiveNumericalCurveClasses X.structureMap := by
    rw [hv₂, happ₂]
    simp only [AddMonoidHom.comp_apply]
    exact SourceMapInjective.properPushforward_mem_effective (fst X.over Pline).left
      (Over.w (fst X.over Pline))
      (SourceMapInjective.properPushforward_mem_effective (masterBlowupCentre X.over I).blowUpπ rfl
        hδ₂eff)
  obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample X
  have hn₁ : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁).val.1 = 0 :=
    (effectiveNumericalCurveClasses_pair_eq_zero X ω hn₁eff hn₂eff h).1
  haveI : IsProper (snd X.over Pline).left := by
    change IsProper (pullback.snd X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  haveI : IsProper (Pline).hom := by
    change IsProper (ProjectiveSpace.toBase (Fin 2) S)
    infer_instance
  let J := masterBlowupCentre X.over I
  let φ := J.blowUpπ
  let v := φ ≫ (X.over ⊗ Pline).hom
  let p := φ ≫ (snd X.over Pline).left
  let q := φ ≫ (fst X.over Pline).left
  have hp : p ≫ (Pline).hom = v := by simp only [p, v, Category.assoc, Over.w]
  have hq : q ≫ X.structureMap = v := by
    exact (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) (Over.w (fst X.over Pline)))
  letI : IsProper v := inferInstanceAs (IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom))
  have : IsProper (p ≫ (Pline).hom) := by rw [hp]; infer_instance
  letI : IsProper p := IsProper.of_comp p (Pline).hom
  have : IsProper (q ≫ X.structureMap) := by rw [hq]; infer_instance
  letI : IsProper q := IsProper.of_comp q X.structureMap
  letI : CompactSpace J.blowUp := QuasiCompact.compactSpace_of_compactSpace v
  let h₀ := scalingActionEndpoint_ker_isEffectiveCartier (B := S) 0
  let h₁ := scalingActionEndpoint_ker_isEffectiveCartier (B := S) 1
  let L := (InvertibleSheaf.pullback p).obj h₀.toInvertibleSheaf.dual
  let M := g.deformationCartier.toInvertibleSheaf.dual
  have hinf (d) : degreeOnNumericalQuotient v
      (degenerationInfinityDivisorEffectiveCartier X.over I _ g).toInvertibleSheaf.dual d =
      degreeOnNumericalQuotient v L d := by
    refine (degree_dual_toInvertibleSheaf_of_eq_comap p hp h₁ _
      (blowupInfinityDivisor_eq_comap_snd X.over I _ g) d).trans ?_
    exact (masterVerticalEndpointDegree h₀ h₁ _).symm.trans
      (quotientProjectionFormula p hp h₀.toInvertibleSheaf.dual d).symm
  have hpos (d) (he : d ∈ effectiveNumericalCurveClasses v) :
      0 ≤ degreeOnNumericalQuotient v L d := by
    obtain ⟨hGeom, hcompact, L', hL'iso, hUnique, hdeg1, hKbot, eQ, heQ, heQ1, heff⟩ :=
      projectiveLineNumericalStatement
    rw [quotientProjectionFormula p hp h₀.toInvertibleSheaf.dual d]
    refine le_trans ?_ (masterVerticalEndpointDegree h₀ h₁ (properNumericalCurvePushforward p hp d)).symm.le
    rw [masterEndpoint_degree_eq h₁ L' hL'iso]
    have he' := SourceMapInjective.properPushforward_mem_effective p hp he
    obtain ⟨n, hn⟩ := (heff _).mp he'
    have hdeg (β) : degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) L' β = eQ β := by
      refine QuotientAddGroup.induction_on β ?_
      intro z
      simp only [degreeOnNumericalQuotient, QuotientAddGroup.lift_mk']
      exact (heQ z).symm
    rw [hdeg, hn]
    exact Int.natCast_nonneg n
  have hqzero : properNumericalCurvePushforward q hq δ₁ = 0 := by
    rw [hv₁, happ₁] at hn₁
    exact (BlowupCoefficientRings.properNumericalCurvePushforward_comp_apply φ
      (show φ ≫ (X.over ⊗ Pline).hom = v from rfl) (fst X.over Pline).left
      (Over.w (fst X.over Pline)) δ₁).symm.trans hn₁
  have hle : (scalingActionEndpoint (B := S) 0).left.ker.comap p ≤ J.comap φ := by
    rw [Scheme.IdealSheafData.comap_comp]
    apply Scheme.IdealSheafData.comap_mono
    unfold J
    rw [masterBlowupCentre_def]
    let Z : Over S := Over.mk (I.subschemeι ≫ X.over.hom)
    let j : Z ⊗ 𝟙_ (Over S) ⟶ X.over ⊗ Pline :=
      (Over.homMk I.subschemeι rfl : Z ⟶ X.over) ⊗ₘ scalingActionEndpoint (B := S) 0
    have hj : j ≫ snd X.over Pline = snd Z (𝟙_ (Over S)) ≫ scalingActionEndpoint (B := S) 0 := by
      simp [j]
    exact Scheme.IdealSheafData.comap_le_ker_of_le_ker (congrArg CommaMorphism.left hj) le_rfl
  have hdiff : 0 ≤ degreeOnNumericalQuotient v L δ₁ - degreeOnNumericalQuotient v M δ₁ := by
    refine degreeOn_sub_nonneg_of_pushforward_eq_zero X ω v L M
      (properNumericalCurvePushforward q hq)
      (fun _ h => SourceMapInjective.properPushforward_mem_effective q hq h) ?_ hδ₁eff hqzero
    rintro ⟨y, hy⟩ hpush
    let C := AlgebraicGeometry.cycleComponent J.blowUp y
    let i := AlgebraicGeometry.cycleComponentι J.blowUp y
    letI : C.Over S := ⟨i ≫ v⟩
    letI : C.IsCurveOver ℂ :=
      { toIsIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral C)
        toIsProper := inferInstanceAs (IsProper (i ≫ v))
        topologicalKrullDim_eq_one := by
          unfold C
          rw [AlgebraicGeometry.topologicalKrullDim_cycleComponent, hy]
          norm_num }
    have hi : i.base (genericPoint C) = y := HodgeAtoms.Chow.cycleComponentι_genericPoint y
    have hc := eq_of_properPushforward_single_eq_zero X v q hq C i rfl y hy hi hpush
    apply sub_nonneg.mpr
    rw [oneCyclePairing_single_eq_eulerDegree v M y hy C i rfl hi]
    by_cases hout : ∃ c : C, p (i c) ∉ (scalingActionEndpoint (B := S) 0).left.ker.support
    · rw [oneCyclePairing_single_eq_eulerDegree v L y hy C i rfl hi]
      exact verticalExceptionalDegreeBound p h₀ g.deformationCartier hle C i hout
    · push Not at hout
      obtain ⟨U, hU, hu⟩ := masterVerticalZero_affine X (i ≫ φ) (q y) hc hout
      exact (eulerDegree_comap_of_affine_image φ J g.deformationCartier C i U hU hu).trans
        (hpos _ (curveCycle_mem_effectiveNumericalCurveClasses v y hy))
  refine ⟨hn₁, ?_, ?_⟩
  · rw [hv₁, happ₁]
    change 0 ≤ degreeOnNumericalQuotient v
      (degenerationInfinityDivisorEffectiveCartier X.over I _ g).toInvertibleSheaf.dual δ₁
    rw [hinf]
    exact hpos δ₁ hδ₁eff
  · rw [hv₁, happ₁]
    change 0 ≤ degreeOnNumericalQuotient v
      (degenerationInfinityDivisorEffectiveCartier X.over I _ g).toInvertibleSheaf.dual δ₁ +
      -degreeOnNumericalQuotient v M δ₁
    rw [hinf, ← sub_eq_add_neg]
    exact hdiff

end HodgeAtoms
