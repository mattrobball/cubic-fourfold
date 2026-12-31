module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_tangent_degree_on_integral_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_degree_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
public import Mathlib.Tactic.Linarith

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The lattice weight of the source Novikov exponent is twice the tangent first Chern
degree. -/
@[blueprint "master_fourier_homogeneous_input_values_exponent_source"]
theorem exponentWeightSource (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsProper (X.over.left ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) (X.over.left ↘ Spec (.of ℂ))] :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ d, lat.1.2.2.2 (ex.1 d) = 2 *
      numericalTangentFirstChernDegree (k := ℂ) (X := X.over.left)
        (TopologicalSpace.dim X.over.left) d := by
  intro lat ex d
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.over.hom)
  haveI : Smooth (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth X.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  rw [masterFourierNovikovExponents_fst]
  rw [equivariantCurveLattice_weight X.over I r hr codimension _ g
    (TopologicalSpace.dim X.over.left)]
  rw [← actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree X.over
    (TopologicalSpace.dim X.over.left) d]
  change grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.over.left)
      (TopologicalSpace.dim X.over.left) (r : ℤ) (d.val, 0) =
    grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.over.left)
      (TopologicalSpace.dim X.over.left) 0 (d.val, 0)
  simp [grading_of_curve_monomials.gradingOfCurveMonomials]


/-- The dimension of X is the dimension of the center plus the codimension. -/
@[blueprint "master_fourier_homogeneous_input_values_exponent_dim"]
theorem dimSubAdd (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    TopologicalSpace.dim X.over.left = TopologicalSpace.dim I.subscheme + r := by
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme)
      (I.subschemeι ≫ X.over.hom) :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  have hjac : JacobsonSpace I.subscheme :=
    LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
  obtain ⟨z0⟩ := (inferInstance : Nonempty I.subscheme)
  obtain ⟨z, hzClosed, -, -⟩ :=
    exists_isClosed_singleton_mem_specializes isClosed_univ (Set.mem_univ z0)
  have hzXClosed : IsClosed ({I.subschemeι z} : Set X.over.left) := by
    simpa using I.subschemeι.isClosedEmbedding.isClosedMap {z} hzClosed
  have hcz : Order.coheight z = (TopologicalSpace.dim I.subscheme : ℕ∞) :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
      (f := I.subschemeι ≫ X.over.hom) (d := TopologicalSpace.dim I.subscheme) z hzClosed
  have hcX : Order.coheight (I.subschemeι z) =
      (TopologicalSpace.dim X.over.left : ℕ∞) :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
      (f := X.over.hom) (d := TopologicalSpace.dim X.over.left) (I.subschemeι z) hzXClosed
  obtain ⟨m, hm, hmr⟩ := codimension z
  have hmdZ : m = TopologicalSpace.dim I.subscheme := by exact_mod_cast hm.trans hcz
  have hmdX : m + r = TopologicalSpace.dim X.over.left := by exact_mod_cast hmr.trans hcX
  omega

/-- The tangent grading on the blowup at zero shift, in terms of the pushforward class and
the exceptional degree. -/
@[blueprint "master_fourier_homogeneous_input_values_exponent_grading"]
theorem gradingBlowupRelation (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    [IsProper I.blowUpπ] [IsProper (Bl[X.over,I]).hom] [IsProper X.over.hom]
    [IsProper (smoothCenterBlowupVariety X I r hr codimension).over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (smoothCenterBlowupVariety X I r hr codimension).over.hom] :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let O_D := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      I.exceptionalDivisor
      ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I.exceptionalDivisor).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))
    let push : _ →+ _ := properNumericalCurvePushforward I.blowUpπ
      (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
    ∀ e : effectiveNumericalCurveClasses Xt.structureMap,
      actualNovikovGrading Xt.over (TopologicalSpace.dim X.over.left) e =
        actualNovikovGrading X.over (TopologicalSpace.dim X.over.left)
            ⟨push e.val, SourceMapInjective.properPushforward_mem_effective I.blowUpπ
              (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom) e.property⟩
          - 2 * ((r : ℤ) - 1) * degreeOnNumericalQuotient Xt.over.hom O_D e.val := by
  intro Xt O_D push e
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProper X.over.hom := inferInstance
  haveI : IsProper I.blowUpπ := by
    letI := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have hdX_eq := dimSubAdd X I r hr codimension
  have hrd : r ≤ TopologicalSpace.dim X.over.left := by omega
  haveI : SmoothOfRelativeDimension
      (TopologicalSpace.dim X.over.left - r) (I.subschemeι ≫ X.over.hom) := by
    have h := SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
    have hdimZ : TopologicalSpace.dim I.subscheme =
        TopologicalSpace.dim X.over.left - r := by omega
    rwa [hdimZ] at h
  haveI : SmoothOfRelativeDimension
      (TopologicalSpace.dim X.over.left - r) (I.subschemeι ≫ X.structureMap) :=
    inferInstanceAs (SmoothOfRelativeDimension
      (TopologicalSpace.dim X.over.left - r) (I.subschemeι ≫ X.over.hom))
  haveI : IsProjective X.over.hom := X.projective
  haveI : LocallyOfFiniteType X.structureMap :=
    inferInstanceAs (LocallyOfFiniteType X.over.hom)
  haveI : QuasiCompact X.structureMap := inferInstanceAs (QuasiCompact X.over.hom)
  haveI : FiniteType X.structureMap := FiniteType.mk
  haveI : FiniteType (I.subschemeι ≫ X.structureMap) := FiniteType.mk
  haveI : Smooth (I.subschemeι ≫ X.structureMap) :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  have hZ : SmoothConnectedClosedSubvariety X.structureMap I.subschemeι
      (I.subschemeι ≫ X.structureMap) :=
    SmoothConnectedClosedSubvariety.of_isClosedImmersion rfl
  have key : ∀ (β : oneCycleGroup Xt.scheme ⧸
        (⨅ L, (oneCyclePairing Xt.structureMap L).ker))
      (h : β ∈ effectiveNumericalCurveClasses Xt.structureMap),
      actualNovikovGrading Xt.over (TopologicalSpace.dim X.over.left) ⟨β, h⟩ =
        actualNovikovGrading X.over (TopologicalSpace.dim X.over.left)
            ⟨push β, SourceMapInjective.properPushforward_mem_effective I.blowUpπ
              (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom) h⟩
          - 2 * ((r : ℤ) - 1) * degreeOnNumericalQuotient Xt.over.hom O_D β := by
    intro β h
    have hβ' : β ∈ effectiveNumericalCurveClassesOverField Xt.scheme
        (oneCyclePairing Xt.structureMap) := by
      rw [← effectiveNumericalCurveClasses_eq]
      exact h
    rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClassesOverField_def] at hβ'
    induction hβ' using AddSubmonoid.closure_induction with
    | mem δ hδ =>
      obtain ⟨x, rfl⟩ := hδ
      exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowupTangentDegreeOnIntegralCurve
        X (TopologicalSpace.dim X.over.left) r I hZ hr hrd
        ⟨x.val, by
          obtain ⟨n, hheight, hn⟩ :=
            TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp x.property
          have hn' : n = 1 := Int.ofNat.inj hn
          rw [hn'] at hheight
          exact hheight⟩
    | zero =>
      have e0 : (⟨0, h⟩ : effectiveNumericalCurveClasses Xt.structureMap) = 0 := rfl
      have e0' : ∀ (h' : push 0 ∈ effectiveNumericalCurveClasses X.structureMap),
          (⟨push 0, h'⟩ : effectiveNumericalCurveClasses X.structureMap) = 0 :=
        fun h' => Subtype.ext (map_zero _)
      rw [e0]
      simp only [map_zero, mul_zero, sub_zero]
      exact (map_zero _).symm.trans (congrArg _ (e0' _)).symm
    | add a b ha hb iha ihb =>
      have haE : a ∈ effectiveNumericalCurveClasses Xt.structureMap := by
        rw [effectiveNumericalCurveClasses_eq,
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClassesOverField_def]
        exact ha
      have hbE : b ∈ effectiveNumericalCurveClasses Xt.structureMap := by
        rw [effectiveNumericalCurveClasses_eq,
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClassesOverField_def]
        exact hb
      have e1 : (⟨a + b, h⟩ : effectiveNumericalCurveClasses Xt.structureMap) =
          ⟨a, haE⟩ + ⟨b, hbE⟩ := rfl
      have e2 : (⟨push (a + b), SourceMapInjective.properPushforward_mem_effective
          I.blowUpπ (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom) h⟩ :
          effectiveNumericalCurveClasses X.structureMap) =
        ⟨push a, SourceMapInjective.properPushforward_mem_effective I.blowUpπ
          (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom) haE⟩ +
        ⟨push b, SourceMapInjective.properPushforward_mem_effective I.blowUpπ
          (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom) hbE⟩ := by
        apply Subtype.ext
        show push (a + b) = push a + push b
        exact map_add _ _ _
      rw [e1, e2]
      simp only [map_add]
      linarith [iha haE, ihb hbE]
  exact key e.val e.property

/-- The lattice weight of the blowup Novikov exponent is twice the tangent first Chern
degree on the blowup. -/
@[blueprint "master_fourier_homogeneous_input_values_exponent_blowup"]
theorem exponentWeightBlowup (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsProper (X.over.left ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) (X.over.left ↘ Spec (.of ℂ))]
    [IsProper ((smoothCenterBlowupVariety X I r hr codimension).over.left ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension
      (TopologicalSpace.dim (smoothCenterBlowupVariety X I r hr codimension).over.left)
      ((smoothCenterBlowupVariety X I r hr codimension).over.left ↘ Spec (.of ℂ))] :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    ∀ d, lat.1.2.2.2 (ex.2.1 d) = 2 *
      numericalTangentFirstChernDegree (k := ℂ) (X := Xt.over.left)
        (TopologicalSpace.dim Xt.over.left) d := by
  intro lat ex Xt d
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProper X.over.hom := inferInstance
  haveI : IsProper I.blowUpπ := by
    letI := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  haveI : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have hdX_eq := dimSubAdd X I r hr codimension
  have hrd : r ≤ TopologicalSpace.dim X.over.left := by omega
  haveI : SmoothOfRelativeDimension
      (TopologicalSpace.dim X.over.left - r) (I.subschemeι ≫ X.over.hom) := by
    have h := SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
    have hdimZ : TopologicalSpace.dim I.subscheme =
        TopologicalSpace.dim X.over.left - r := by omega
    rwa [hdimZ] at h
  have hdimT : TopologicalSpace.dim Xt.over.left = TopologicalSpace.dim X.over.left := by
    haveI h1 : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) Xt.over.hom := by
      have h := smoothOfRelativeDimension_blowUpπ_comp_of_smooth (f := X.over.hom)
        (n := TopologicalSpace.dim X.over.left) (Z := I)
      exact h
    exact SmoothOfRelativeDimension.dim_eq Xt.over.hom (TopologicalSpace.dim X.over.left)
  haveI : IsProper (smoothCenterBlowupVariety X I r hr codimension).over.hom :=
    inferInstanceAs (IsProper Xt.over.hom)
  haveI : SmoothOfRelativeDimension
      (TopologicalSpace.dim (smoothCenterBlowupVariety X I r hr codimension).over.left)
      (smoothCenterBlowupVariety X I r hr codimension).over.hom := by
    haveI h1 : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) Xt.over.hom := by
      have h := smoothOfRelativeDimension_blowUpπ_comp_of_smooth (f := X.over.hom)
        (n := TopologicalSpace.dim X.over.left) (Z := I)
      exact h
    rw [← hdimT] at h1
    exact h1
  let O_D := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
    I.exceptionalDivisor
    ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I.exceptionalDivisor).mpr
      (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))
  let push : _ →+ _ := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
  let exc : _ →+ ℤ := degreeOnNumericalQuotient (Bl[X.over,I]).hom
    g.ordinaryCartier.toInvertibleSheaf.dual
  have hkey : ex.2.1 d = (push d.val, ![0, -exc d.val, exc d.val]) :=
    masterFourierNovikovExponents_blowup_apply X I r hr codimension g d
  have hODE : ∀ β, degreeOnNumericalQuotient Xt.over.hom O_D β = exc β := by
    intro β
    obtain ⟨ρ, hρ⟩ := HodgeAtoms.BlowupCoefficientRings.oneCyclePairing_picardHom Xt.over.hom
    have hclass : LineBundleClass.mk O_D =
        LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf.dual := by
      rw [LineBundleClass.mk_eq_mk_iff]
      refine ⟨?_⟩
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
        AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
      exact (SheafOfModules.dualIso (sheafToModulesIso I.exceptionalDivisor)).symm
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective β
    calc degreeOnNumericalQuotient Xt.over.hom O_D β
        = oneCyclePairing Xt.over.hom O_D z := by
          rw [← hz]
          exact degreeOnNumericalQuotient_mk _ _ _
      _ = ρ (Additive.ofMul (LineBundleClass.mk O_D)) z :=
          (DFunLike.congr_fun (hρ O_D) z).symm
      _ = ρ (Additive.ofMul (LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf.dual)) z :=
          congrArg (fun L => ρ (Additive.ofMul L) z) hclass
      _ = oneCyclePairing Xt.over.hom g.ordinaryCartier.toInvertibleSheaf.dual z :=
          DFunLike.congr_fun (hρ _) z
      _ = degreeOnNumericalQuotient Xt.over.hom g.ordinaryCartier.toInvertibleSheaf.dual β := by
          rw [← hz]
          exact (degreeOnNumericalQuotient_mk _ _ _).symm
      _ = exc β := rfl
  haveI : IsProper (X.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper X.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
  have hw : lat.1.2.2.2 =
      grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.over.left)
        (TopologicalSpace.dim X.over.left) (r : ℤ) :=
    equivariantCurveLattice_weight X.over I r hr codimension _ g
      (TopologicalSpace.dim X.over.left)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) Xt.over.hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth (f := X.over.hom)
      (n := TopologicalSpace.dim X.over.left) (Z := I)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (smoothCenterBlowupVariety X I r hr codimension).over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) Xt.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (Xt.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) Xt.over.hom)
  calc lat.1.2.2.2 (ex.2.1 d)
      = grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.over.left)
          (TopologicalSpace.dim X.over.left) (r : ℤ) (push d.val, ![0, -exc d.val, exc d.val]) := by
        rw [hkey, hw]
        rfl
    _ = grading_of_curve_monomials.gradingOfCurveMonomials (k := ℂ) (X := X.over.left)
          (TopologicalSpace.dim X.over.left) 0 (push d.val, 0) -
          2 * ((r : ℤ) - 1) * exc d.val := by
        simp [grading_of_curve_monomials.gradingOfCurveMonomials]
        ring
    _ = actualNovikovGrading X.over (TopologicalSpace.dim X.over.left)
          ⟨push d.val, SourceMapInjective.properPushforward_mem_effective I.blowUpπ
            (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom) d.property⟩ -
          2 * ((r : ℤ) - 1) * exc d.val := rfl
    _ = actualNovikovGrading Xt.over (TopologicalSpace.dim X.over.left) d := by
        rw [gradingBlowupRelation X I r hr codimension d, hODE d.val]
    _ = 2 * numericalTangentFirstChernDegree (k := ℂ) (X := Xt.over.left)
          (TopologicalSpace.dim Xt.over.left) d := by
        convert actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Xt.over
          (TopologicalSpace.dim X.over.left) d using 2
        congr 1
        congr 1

end HodgeAtoms
