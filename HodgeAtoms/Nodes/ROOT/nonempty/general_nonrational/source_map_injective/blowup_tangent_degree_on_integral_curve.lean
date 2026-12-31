module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.grading_tangent_det_apply_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

open HodgeAtoms
open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open one_cycle_group (curveEquivalence)

open gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials (gradingOfCurveMonomials)
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward (properNumericalCurvePushforward)

/-- Twice the tangent first Chern degree of an integral curve on a smooth blowup, expressed
using its numerical pushforward and its intersection with the exceptional divisor. -/
@[blueprint "blowup_tangent_degree_on_integral_curve"]
theorem blowupTangentDegreeOnIntegralCurve
    (Y : SmoothProjectiveComplexVariety) (d r : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (Z : Y.scheme.IdealSheafData)
    (_hZ : SmoothConnectedClosedSubvariety Y.structureMap Z.subschemeι
      (Z.subschemeι ≫ Y.structureMap))
    [SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ Y.structureMap)]
    (_hr : 2 ≤ r) (hrd : r ≤ d)
    (x : {x : Z.blowUp // Order.height x = 1}) :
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
    let N := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.blowUp,
      (oneCyclePairing fBl L).ker
    letI : CompactSpace Z.blowUp := QuasiCompact.compactSpace_of_compactSpace fBl
    let β := QuotientAddGroup.mk' N ((curveEquivalence Z.blowUp).symm (Finsupp.single x 1))
    let baseGrading := gradingOfCurveMonomials (k := ℂ) (X := Y.scheme) d 0
    let blowupGrading := gradingOfCurveMonomials (k := ℂ) (X := Z.blowUp) d 0
    blowupGrading (β, 0) =
      baseGrading (push β, 0) - 2 * ((r : ℤ) - 1) * degreeOnNumericalQuotient fBl O_D β := by
  intro fBl D hD O_D push N β baseGrading blowupGrading
  let : IsProper Z.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π Z
  let : IsProper fBl := inferInstanceAs (IsProper (Z.blowUpπ ≫ Y.structureMap))
  let : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let : Z.blowUp.Over (Spec (.of ℂ)) := ⟨fBl⟩
  let : IsProper (Y.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  let : IsProper (Z.blowUp ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper fBl)
  let : SmoothOfRelativeDimension d (Y.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.structureMap)
  let : SmoothOfRelativeDimension d (Z.blowUp ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_blowUpπ_comp Y.structureMap d r Z hrd
  let : CompactSpace Z.blowUp := QuasiCompact.compactSpace_of_compactSpace fBl
  let detBlow := tangentDeterminant (R := ℂ) (X := Z.blowUp) d
  let detBase := tangentDeterminant (R := ℂ) (X := Y.scheme) d
  have hblow : blowupGrading (β, 0) = 2 * degreeOnNumericalQuotient fBl detBlow β :=
    gradingTangentDetApplyZero (k := ℂ) (X := Z.blowUp) d 0 β
  have hbase : baseGrading (push β, 0) = 2 * degreeOnNumericalQuotient Y.structureMap detBase (push β) :=
    gradingTangentDetApplyZero (k := ℂ) (X := Y.scheme) d 0 (push β)
  have hcanon : Nonempty (detBlow ≅
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detBase)
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
          (TauCeti.tensorPow O_D (r - 1)))) :=
    blowupCanonicalDetIso Y.structureMap d r Z _hr hrd
  obtain ⟨htensor, hiso, hdual, hpow, htriv⟩ := numericalDegreeTensorAdditive fBl
  have hproj := HodgeAtoms.quotientProjectionFormula (v := fBl) (w := Y.structureMap) Z.blowUpπ rfl detBase β
  rw [hblow, hbase]
  have hdegIso : degreeOnNumericalQuotient fBl detBlow β =
      degreeOnNumericalQuotient fBl
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detBase)
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
            (TauCeti.tensorPow O_D (r - 1)))) β :=
    hiso detBlow _ hcanon β
  have hdegTensor : degreeOnNumericalQuotient fBl
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detBase)
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
          (TauCeti.tensorPow O_D (r - 1)))) β =
      degreeOnNumericalQuotient fBl
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detBase) β +
      degreeOnNumericalQuotient fBl
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
          (TauCeti.tensorPow O_D (r - 1))) β :=
    htensor _ _ β
  have hdegDual : degreeOnNumericalQuotient fBl
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
        (TauCeti.tensorPow O_D (r - 1))) β =
      - degreeOnNumericalQuotient fBl (TauCeti.tensorPow O_D (r - 1)) β :=
    hdual _ β
  have hdegPow : degreeOnNumericalQuotient fBl (TauCeti.tensorPow O_D (r - 1)) β =
      ((r - 1 : ℕ) : ℤ) * degreeOnNumericalQuotient fBl O_D β :=
    hpow O_D (r - 1) β
  have hdegPull : degreeOnNumericalQuotient fBl
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detBase) β =
      degreeOnNumericalQuotient Y.structureMap detBase (push β) :=
    hproj
  have hrCast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    have h1r : 1 ≤ r := by omega
    rw [Nat.cast_sub h1r]
    simp
  calc
    2 * degreeOnNumericalQuotient fBl detBlow β
        = 2 * (degreeOnNumericalQuotient fBl
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detBase) β +
          (- ((r - 1 : ℕ) : ℤ) * degreeOnNumericalQuotient fBl O_D β)) := by
      rw [hdegIso, hdegTensor, hdegDual, hdegPow]
      ring
    _ = 2 * degreeOnNumericalQuotient Y.structureMap detBase (push β) -
          2 * ((r : ℤ) - 1) * degreeOnNumericalQuotient fBl O_D β := by
      rw [hdegPull, hrCast]
      ring

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
