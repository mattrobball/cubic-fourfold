module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_tangent_degree_on_integral_curve
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension)

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

open HodgeAtoms

open gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials (gradingOfCurveMonomials)
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward (properNumericalCurvePushforward)

/-- Homogeneity of a blowup Novikov–bulk monomial gives the grading formula downstairs
and determines its exceptional divisor intersection at fixed degree, pushforward and monomial.
Evaluating the curve-monomial grading at zero auxiliary exponents gives twice the tangent
first Chern degree. The bulk monomial degree is `Finsupp.weight` with the variable weights
of `coefficientRings`. -/
@[blueprint "ROOT.nonempty.general_nonrational.source_map_injective.fixed_degree_determines_exceptional_intersection"]
theorem fixedDegreeDeterminesExceptionalIntersection
    (Y : SmoothProjectiveComplexVariety) (d r : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (Z : Y.scheme.IdealSheafData)
    (hZ : SmoothConnectedClosedSubvariety Y.structureMap Z.subschemeι
      (Z.subschemeι ≫ Y.structureMap))
    [SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ Y.structureMap)]
    (hr : 2 ≤ r) (hrd : r ≤ d)
    {m s : ℕ} (_hms : m ≤ s)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (_hk : ∀ i, 2 ≤ k i)
    (I : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) (w : ℤ) :
    let fBl := Z.blowUpπ ≫ Y.structureMap
    letI : IsProper Z.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π Z
    letI : IsProper fBl := inferInstanceAs (IsProper (Z.blowUpπ ≫ Y.structureMap))
    letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
    letI : Z.blowUp.Over (Spec (.of ℂ)) := ⟨fBl⟩
    letI : IsProper (Y.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
    letI : IsProper (Z.blowUp ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper fBl)
    letI : SmoothOfRelativeDimension d (Y.scheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension d Y.structureMap)
    letI : SmoothOfRelativeDimension d (Z.blowUp ↘ Spec (.of ℂ)) :=
      smoothOfRelativeDimension_blowUpπ_comp Y.structureMap d r Z hrd
    let D := Z.exceptionalDivisor
    let hD : D.IsEffectiveCartierIdeal :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π Z)
    let O_D :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        D hD
    let push := properNumericalCurvePushforward (v := fBl) (w := Y.structureMap) Z.blowUpπ rfl
    let baseNovikovDegree :=
      (gradingOfCurveMonomials (k := ℂ) (X := Y.scheme) d 0).comp (AddMonoidHom.inl _ _)
    let blowupNovikovDegree :=
      (gradingOfCurveMonomials (k := ℂ) (X := Z.blowUp) d 0).comp (AddMonoidHom.inl _ _)
    let exceptionalDegree := degreeOnNumericalQuotient fBl O_D
    let variableWeight : Option {i : Fin (s + 1) // m < i.val} → ℤ := fun
      | none => 2
      | some j => 2 - 2 * (k j : ℤ)
    let bulkDegree := Finsupp.weight variableWeight I
    (∀ (β : effectiveNumericalCurveClasses fBl),
      w = blowupNovikovDegree β.val + bulkDegree →
      w = baseNovikovDegree (push β.val) - 2 * ((r : ℤ) - 1) * exceptionalDegree β.val
        + bulkDegree) ∧
    (∀ (β₁ β₂ : effectiveNumericalCurveClasses fBl)
       α,
      push β₁.val = α → push β₂.val = α →
      w = blowupNovikovDegree β₁.val + bulkDegree → w = blowupNovikovDegree β₂.val + bulkDegree →
      exceptionalDegree β₁.val = exceptionalDegree β₂.val) := by
  intro fBl D hD O_D push baseNovikovDegree blowupNovikovDegree exceptionalDegree variableWeight
    bulkDegree
  let : IsProper Z.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π Z
  let : IsProper fBl := inferInstanceAs (IsProper (Z.blowUpπ ≫ Y.structureMap))
  have hchern (β : effectiveNumericalCurveClasses fBl) :
      blowupNovikovDegree β.val =
        baseNovikovDegree (push β.val) - 2 * ((r : ℤ) - 1) * exceptionalDegree β.val := by
    obtain ⟨β, hβ⟩ := β
    change blowupNovikovDegree β =
      baseNovikovDegree (push β) - 2 * ((r : ℤ) - 1) * exceptionalDegree β
    rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def] at hβ
    induction hβ using AddSubmonoid.closure_induction with
    | mem γ hγ =>
      obtain ⟨x, rfl⟩ := hγ
      have hx : Order.height x.val = 1 := by
        obtain ⟨n, hheight, hn⟩ := mem_pointsOfDimension.mp x.property
        have hn' : n = 1 := Int.ofNat.inj hn
        simpa [hn'] using hheight
      exact blowupTangentDegreeOnIntegralCurve Y d r Z hZ hr hrd ⟨x.val, hx⟩
    | zero =>
      erw [blowupNovikovDegree.map_zero, push.map_zero, baseNovikovDegree.map_zero,
        exceptionalDegree.map_zero, mul_zero, sub_zero]
    | add γ δ _ _ hγ hδ =>
      erw [blowupNovikovDegree.map_add, push.map_add, baseNovikovDegree.map_add,
        exceptionalDegree.map_add, hγ, hδ]
      ring
  have hformula (β : effectiveNumericalCurveClasses fBl)
      (hdegree : w = blowupNovikovDegree β.val + bulkDegree) :
      w = baseNovikovDegree (push β.val) - 2 * ((r : ℤ) - 1) * exceptionalDegree β.val
        + bulkDegree := by
    rwa [hchern β] at hdegree
  refine ⟨hformula, ?_⟩
  intro β₁ β₂ α hpush₁ hpush₂ hdegree₁ hdegree₂
  have h₁ := hformula β₁ hdegree₁
  have h₂ := hformula β₂ hdegree₂
  rw [hpush₁] at h₁
  rw [hpush₂] at h₂
  have hfactor : 2 * ((r : ℤ) - 1) ≠ 0 := by omega
  apply mul_left_cancel₀ hfactor
  calc
    2 * ((r : ℤ) - 1) * exceptionalDegree β₁.val =
        baseNovikovDegree α + bulkDegree - w := by linarith only [h₁]
    _ = 2 * ((r : ℤ) - 1) * exceptionalDegree β₂.val := by linarith only [h₂]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
