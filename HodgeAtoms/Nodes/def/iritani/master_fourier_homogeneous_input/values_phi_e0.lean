module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights.degeneration_ample_sheaves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The integer energy `e₀` on the equivariant curve lattice from an ample sheaf on the
blowup expressed in Picard generators: it agrees with the ample degree on the effective
coordinate monoid, is strictly positive there off zero, has finite real sublevels there, and
takes the stated values on the four ray generators, with `0 < aH + bH` and `0 < -bH`. -/
@[blueprint "master_fourier_homogeneous_input_values_phi_e0"]
theorem coneE0_exists (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∃ (H : InvertibleSheaf C[X.over,I].blowUp) (aH bH : ℤ) (e₀ : Λ →+ ℤ),
      HodgeAtoms.IsAmple C[X.over,I].blowUp H ∧
      (∀ q : Λ, q ∈ lat.2.1.1 → q.2 2 = 0) ∧
      (∀ q : Λ, q ∈ lat.2.1.1 → 0 ≤ e₀ q) ∧
      (∀ q : Λ, q ∈ lat.2.1.1 → q ≠ 0 → 0 < e₀ q) ∧
      (∀ B : ℝ, {q : Λ | q ∈ lat.2.1.1 ∧ (e₀ q : ℝ) ≤ B}.Finite) ∧
      e₀ (0, ![1, 0, -1]) = aH ∧ e₀ (0, ![0, -1, 1]) = bH ∧
      e₀ (0, ![0, 1, -1]) = -bH ∧ e₀ (0, ![0, 0, 1]) = 0 ∧
      0 < aH + bH ∧ 0 < -bH := by
  classical
  intro Λ lat
  let XP1 : Over S := X.over ⊗ Pline
  let pr1 := (fst X.over Pline).left
  have hpr1 : IsProper pr1 := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  let phiHat := C[X.over,I].blowUpπ
  have hphiHat : IsProper phiHat := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  have hphiBase : phiHat ≫ XP1.hom = w := rfl
  let NW := oneCycleGroup C[X.over,I].blowUp ⧸
    (⨅ L : InvertibleSheaf C[X.over,I].blowUp, (oneCyclePairing w L).ker)
  let c : NW →+ N₁[X.over] × (Fin 3 → ℤ) := lat.1.2.1
  let QW := lat.2.1.1
  obtain ⟨⟨AX, hAX⟩, ⟨H, hH⟩⟩ := degenerationAmpleSheaves_exists X.over C[X.over,I]
  obtain ⟨MH, aH, bH, hH_pic⟩ :=
    degenerationBlowup_picard_generated X.over I r hr codimension _ g H
  let XinfL : InvertibleSheaf C[X.over,I].blowUp :=
    (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X.over I _ g).toInvertibleSheaf.dual
  let DhatL : InvertibleSheaf C[X.over,I].blowUp :=
    g.deformationCartier.toInvertibleSheaf.dual
  let e₀ : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℤ :=
    { toFun := fun x => degreeOnNumericalQuotient X.over.hom MH x.1 + aH * x.2 0 - bH * x.2 1
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add]; ring }
  have he₀_apply : ∀ x : N₁[X.over] × (Fin 3 → ℤ),
      e₀ x = degreeOnNumericalQuotient X.over.hom MH x.1 + aH * x.2 0 - bH * x.2 1 :=
    fun x => rfl
  have hproj_deg : ∀ (L : InvertibleSheaf X.over.left) (δ : NW),
      degreeOnNumericalQuotient X.over.hom L (c δ).1 =
        degreeOnNumericalQuotient w ((InvertibleSheaf.pullback phiHat).obj
          ((InvertibleSheaf.pullback pr1).obj L)) δ := by
    intro L δ
    induction δ using QuotientAddGroup.induction_on with
    | H z =>
      let zXP : oneCycleGroup XP1.left :=
        ⟨AlgebraicCycle.map phiHat (fun x => Order.height x) (fun y => Order.height y) z.1,
          properCycleMap_support phiHat hphiBase z⟩
      have h1 := properCyclePairing_projection_formula phiHat hphiBase
        ((InvertibleSheaf.pullback pr1).obj L) z
      have h2 := properCyclePairing_projection_formula pr1 (Over.w (fst X.over Pline)) L zXP
      exact h2.trans h1
  have he₀_c : ∀ δ : NW, e₀ (c δ) = degreeOnNumericalQuotient w H δ := by
    intro δ
    obtain ⟨ρ, hρ⟩ := oneCyclePairing_picardHom w
    induction δ using QuotientAddGroup.induction_on with
    | H z =>
      have hM : degreeOnNumericalQuotient X.over.hom MH (c (QuotientAddGroup.mk z)).1 =
          oneCyclePairing w ((InvertibleSheaf.pullback phiHat).obj
            ((InvertibleSheaf.pullback pr1).obj MH)) z := hproj_deg MH (QuotientAddGroup.mk z)
      have hInf : (c (QuotientAddGroup.mk z)).2 0 = oneCyclePairing w XinfL z := rfl
      have hD : (c (QuotientAddGroup.mk z)).2 1 = -oneCyclePairing w DhatL z := rfl
      change degreeOnNumericalQuotient X.over.hom MH (c (QuotientAddGroup.mk z)).1 +
          aH * (c (QuotientAddGroup.mk z)).2 0 - bH * (c (QuotientAddGroup.mk z)).2 1 =
        oneCyclePairing w H z
      rw [hM, hInf, hD, ← hρ H, hH_pic, ofMul_mul, ofMul_mul, ofMul_zpow, ofMul_zpow,
        map_add, map_add, map_zsmul, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
        AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hρ, hρ, hρ]
      simp only [zsmul_eq_mul, Int.cast_id]
      dsimp only [phiHat, pr1, XinfL, DhatL]
      ring
  have hQW2 : ∀ q : Λ, q ∈ QW → q.2 2 = 0 := by
    intro q hq
    obtain ⟨δ, _, rfl⟩ := hq
    rfl
  let ωH : AmpleRealDivisorClass C[X.over,I].blowUp :=
    ⟨1, Nat.one_pos, fun _ => H, fun _ => hH, fun _ => 1, fun _ => one_pos⟩
  have hωH_pos := (ampleCurveEnergy_pos_and_finite w ωH).1
  have hωH_fin := (ampleCurveEnergy_pos_and_finite w ωH).2
  have hωH_eq : ∀ δ : NW, ampleCurveEnergy w ωH δ = (degreeOnNumericalQuotient w H δ : ℝ) := by
    intro δ
    change ∑ i : Fin 1, (1 : ℝ) * (degreeOnNumericalQuotient w H δ : ℝ) = _
    simp
  have he₀_pos : ∀ q : Λ, q ∈ QW → q ≠ 0 → 0 < e₀ q := by
    intro q hq hne
    obtain ⟨δ, hδ, rfl⟩ := hq
    have hδne : (⟨δ, hδ⟩ : effectiveNumericalCurveClasses w) ≠ 0 := by
      intro h0
      apply hne
      have hδ0 : δ = 0 := congrArg Subtype.val h0
      rw [hδ0, map_zero]
    have hpos : (0 : ℝ) < (degreeOnNumericalQuotient w H δ : ℝ) := by
      rw [← hωH_eq δ]
      exact hωH_pos ⟨δ, hδ⟩ hδne
    change 0 < e₀ (c δ)
    rw [he₀_c δ]
    exact_mod_cast hpos
  have he₀_nonneg : ∀ q : Λ, q ∈ QW → 0 ≤ e₀ q := by
    intro q hq
    by_cases h0 : q = 0
    · rw [h0, map_zero]
    · exact le_of_lt (he₀_pos q hq h0)
  have hfinQW : ∀ B : ℝ, {q : Λ | q ∈ QW ∧ (e₀ q : ℝ) ≤ B}.Finite := by
    intro B
    have hδfin : {δ : effectiveNumericalCurveClasses w |
        (degreeOnNumericalQuotient w H δ.val : ℝ) ≤ B}.Finite := by
      refine Set.Finite.subset (hωH_fin (B + 1)) ?_
      intro δ hδ
      simp only [Set.mem_ofPred_eq] at hδ ⊢
      rw [hωH_eq δ]
      linarith
    refine Set.Finite.subset (hδfin.image (fun δ => c δ.val)) ?_
    rintro q ⟨hq, hqB⟩
    obtain ⟨δ, hδ, rfl⟩ := hq
    exact ⟨⟨δ, hδ⟩, by have hqB' : (e₀ (c δ) : ℝ) ≤ B := hqB; rwa [he₀_c δ] at hqB', rfl⟩
  obtain ⟨hf1, hf2⟩ := blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr codimension _ g
  have hne1 : ((0, ![1, -1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) ≠ 0 := by
    intro h0
    have := congrFun (congrArg Prod.snd h0) 0
    simp at this
  have hne2 : ((0, ![0, 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) ≠ 0 := by
    intro h0
    have := congrFun (congrArg Prod.snd h0) 1
    simp at this
  have hray : e₀ (0, ![1, 0, -1]) = aH ∧ e₀ (0, ![0, -1, 1]) = bH ∧
      e₀ (0, ![0, 1, -1]) = -bH ∧ e₀ (0, ![0, 0, 1]) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [he₀_apply]
  have hp_pos : 0 < -bH := by
    have h := he₀_pos (0, ![0, 1, 0]) hf2 hne2
    have he : e₀ ((0, ![0, 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = -bH := by simp [he₀_apply]
    omega
  have ha_pos : 0 < aH + bH := by
    have h := he₀_pos (0, ![1, -1, 0]) hf1 hne1
    have he : e₀ ((0, ![1, -1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = aH + bH := by
      simp [he₀_apply]
    omega
  exact ⟨H, aH, bH, e₀, hH, hQW2, he₀_nonneg, he₀_pos, hfinQW,
    hray.1, hray.2.1, hray.2.2.1, hray.2.2.2, ha_pos, hp_pos⟩

end HodgeAtoms
