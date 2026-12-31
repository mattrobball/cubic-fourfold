module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_picard_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Hironaka.Scheme.BlowUp.Glue.Global
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (degreeOnNumericalQuotient)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)

namespace HodgeAtoms

/-- On the blowup of a smooth connected projective complex variety along a smooth connected
closed center of codimension at least two, proper pushforward and intersection with the
exceptional divisor together determine a numerical curve class. -/
@[blueprint "ROOT.nonempty.general_nonrational.source_map_injective.pushforward_exceptional_pair_determines_class"]
theorem pushforwardExceptionalPairDeterminesClass
    (Y : SmoothProjectiveComplexVariety) (n r : ℕ)
    [SmoothOfRelativeDimension n Y.structureMap]
    (I : Y.scheme.IdealSheafData)
    (_hZ : SmoothConnectedClosedSubvariety Y.structureMap I.subschemeι
      (I.subschemeι ≫ Y.structureMap))
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.structureMap)]
    (_hr : 2 ≤ r) (_hrn : r ≤ n) :
    let φ := I.blowUpπ
    letI : IsProper φ := by
      let := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
      exact Scheme.IdealSheafData.blowUp.isProper_π I
    let fBl := φ ≫ Y.structureMap
    letI : IsProper fBl := by
      change IsProper (φ ≫ Y.structureMap)
      infer_instance
    let D := I.exceptionalDivisor
    let hD : D.IsEffectiveCartierIdeal :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)
    let O_D :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        D hD
    let push := properNumericalCurvePushforward (v := fBl) (w := Y.structureMap) φ rfl
    let degree := degreeOnNumericalQuotient fBl O_D
    Function.Injective (fun β => (push β, degree β)) := by
  intro φ fBl D hD O_D push degree
  haveI : IsProper φ := Scheme.IdealSheafData.blowUp.isProper_π I
  haveI : IsProper fBl := by
    change IsProper (φ ≫ Y.structureMap)
    infer_instance
  intro β₁ β₂ h
  have hpush : push β₁ = push β₂ := congrArg Prod.fst h
  have hdeg : degree β₁ = degree β₂ := congrArg Prod.snd h
  obtain ⟨φPic, hφPic⟩ :=
    HodgeAtoms.BlowupCoefficientRings.oneCyclePairing_picardHom fBl
  have hdegree : degree = degreeOnNumericalQuotient fBl O_D := rfl
  have hpush' : push = properNumericalCurvePushforward (v := fBl) (w := Y.structureMap) φ rfl := rfl
  induction β₁ using QuotientAddGroup.induction_on with
  | H z₁ =>
    induction β₂ using QuotientAddGroup.induction_on with
    | H z₂ =>
      apply (QuotientAddGroup.eq_iff_sub_mem).2
      apply AddSubgroup.mem_iInf.mpr
      intro L
      obtain ⟨M, a, hMk⟩ := blowupPicardGenerated Y n r I _hZ _hr _hrn L
      have hOD : oneCyclePairing fBl O_D z₁ = oneCyclePairing fBl O_D z₂ := by
        have h1 : degreeOnNumericalQuotient fBl O_D (QuotientAddGroup.mk'
            (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf I.blowUp,
              (oneCyclePairing fBl A).ker) z₁) =
            degreeOnNumericalQuotient fBl O_D (QuotientAddGroup.mk'
            (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf I.blowUp,
              (oneCyclePairing fBl A).ker) z₂) := by
          rw [hdegree] at hdeg
          exact hdeg
        simpa [degreeOnNumericalQuotient] using h1
      have hPb : oneCyclePairing fBl ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M) z₁ =
          oneCyclePairing fBl ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M) z₂ := by
        have h0 : degreeOnNumericalQuotient fBl
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M)
            (QuotientAddGroup.mk' (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf I.blowUp,
              (oneCyclePairing fBl A).ker) z₁) =
            degreeOnNumericalQuotient fBl
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M)
            (QuotientAddGroup.mk' (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf I.blowUp,
              (oneCyclePairing fBl A).ker) z₂) := by
          rw [quotientProjectionFormula φ (hbase := rfl) M,
            quotientProjectionFormula φ (hbase := rfl) M]
          exact congrArg (degreeOnNumericalQuotient Y.structureMap M) hpush
        simpa [degreeOnNumericalQuotient] using h0
      have hL : oneCyclePairing fBl L z₁ = oneCyclePairing fBl L z₂ := by
        have hmk : Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
            Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M)) +
            a • Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk O_D) := by
          rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, hMk]
          rw [ofMul_mul, ofMul_zpow]
        have h1 : oneCyclePairing fBl L z₁ =
            oneCyclePairing fBl ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M) z₁ +
              a * oneCyclePairing fBl O_D z₁ := by
          calc
            oneCyclePairing fBl L z₁ = φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) z₁ := by rw [hφPic L]
            _ = φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M)) + a • Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk O_D)) z₁ := by rw [hmk]
            _ = (φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M))) + a • φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk O_D))) z₁ := by rw [map_add, map_zsmul]
            _ = φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M))) z₁ + a * φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk O_D)) z₁ := by simp [smul_apply]
            _ = oneCyclePairing fBl ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M) z₁ + a * oneCyclePairing fBl O_D z₁ := by rw [hφPic, hφPic]
        have h2 : oneCyclePairing fBl L z₂ =
            oneCyclePairing fBl ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M) z₂ +
              a * oneCyclePairing fBl O_D z₂ := by
          calc
            oneCyclePairing fBl L z₂ = φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) z₂ := by rw [hφPic L]
            _ = φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M)) + a • Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk O_D)) z₂ := by rw [hmk]
            _ = (φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M))) + a • φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk O_D))) z₂ := by rw [map_add, map_zsmul]
            _ = φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M))) z₂ + a * φPic (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk O_D)) z₂ := by simp [smul_apply]
            _ = oneCyclePairing fBl ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj M) z₂ + a * oneCyclePairing fBl O_D z₂ := by rw [hφPic, hφPic]
        rw [h1, h2, hPb, hOD]
      rw [AddMonoidHom.mem_ker, map_sub, hL, sub_self]

end HodgeAtoms
