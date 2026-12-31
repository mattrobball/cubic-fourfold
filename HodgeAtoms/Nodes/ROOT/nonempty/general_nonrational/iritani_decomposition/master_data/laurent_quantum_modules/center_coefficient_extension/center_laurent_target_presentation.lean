module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

section

variable (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)

variable (d : {a : ℕ // 0 < a} → ℕ)

set_option cleanup.letToHave false in
/-- Present the common coefficient algebra as the bulk and curve completion over the
graded Laurent scalars, for the ample curve energy as curve weight, with finite sublevels on
the deformation cone. -/
@[blueprint "center_laurent_target_presentation"]
theorem centerLaurentTargetPresentation :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let lat := equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ) (hφX : ∀ x ∈ lat.2.1.2.1, x ≠ 0 → 0 < φX x)
      (φXt : (NX × (Fin 3 → ℤ)) →+ ℝ) (hφXt : ∀ x ∈ lat.2.1.2.2, x ≠ 0 → 0 < φXt x),
    let bcr := blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω
      φX hφX φXt hφXt d
    let QW := lat.2.1.1
    let degC := lat.1.2.2.2.comp QW.subtype
    let degA : ℤ := if Even (r : ℤ) then -2 else -1
    ∃ (laur : LaurentGradedCompletionData ℂ 2 degA)
      (wt : QW →+ ℝ) (hwt : ∀ q, 0 ≤ wt q),
      laur = laurentGradedCompletion ℂ 2 (by decide) degA (by
        dsimp only [degA]
        split_ifs <;> decide) ∧
      (∀ B : ℝ, {q : QW | wt q < B}.Finite) ∧
      IsBlowupAmpleCurveWeight ℂ X I r hr hcodim model g ω wt ∧
      let target := @coneBulkGradedCompletion ℂ inferInstance
        laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
        laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 QW inferInstance degC wt hwt d
      target.algebra = bcr.2.2.2.1 := by
  intro NX lat φX hφX φXt hφXt bcr QW degC degA
  let XP1 : Over S := X ⊗ Pline
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline)]
    have : IsProper (fst X Pline).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    infer_instance
  let C := masterBlowupCentre X I
  have hphiHat : IsProper C.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C.blowUpπ ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let MW := effectiveNumericalCurveClasses w
  let coord := lat.1.2.1
  have hcoord_inj : Function.Injective coord :=
    blowupCurveCoordinate_injective (K := ℂ) ℂ X I r hr hcodim model g
  let eMW : MW →+ ℝ := (ampleCurveEnergy w ω).comp MW.subtype
  let coordinateEquiv : MW ≃+ QW := AddSubmonoid.equivMapOfInjective MW coord hcoord_inj
  let eQW : QW →+ ℝ := eMW.comp coordinateEquiv.symm.toAddMonoidHom
  have hMW := ampleCurveEnergy_pos_and_finite w ω
  have hnonneg (q : QW) : 0 ≤ eQW q := by
    by_cases h : q = 0
    · rw [h, map_zero]
    · refine (hMW.1 _ ?_).le
      intro h0
      exact h (coordinateEquiv.symm.injective (h0.trans coordinateEquiv.symm.map_zero.symm))
  have hfin (B : ℝ) : ({q : QW | eQW q < B}).Finite := by
    refine ((hMW.2 B).image coordinateEquiv).subset ?_
    intro q hq
    exact ⟨coordinateEquiv.symm q, hq, coordinateEquiv.apply_symm_apply q⟩
  have hdegA : degA < 0 := by
    dsimp only [degA]
    split_ifs <;> decide
  refine ⟨laurentGradedCompletion ℂ 2 (by decide) degA hdegA, eQW, hnonneg, rfl, hfin, ?_, ?_⟩
  · intro m q hq
    have hm : coordinateEquiv m = q := Subtype.ext hq
    change ampleCurveEnergy w ω (coordinateEquiv.symm q).1 = ampleCurveEnergy w ω m.1
    rw [← hm, AddEquiv.symm_apply_apply]
  · rfl

end

end HodgeAtoms
