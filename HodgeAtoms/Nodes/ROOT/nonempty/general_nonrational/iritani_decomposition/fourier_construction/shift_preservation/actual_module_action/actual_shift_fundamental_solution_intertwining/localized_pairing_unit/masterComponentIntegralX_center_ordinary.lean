module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants

public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin

public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterCenter_eval_zero_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterLocalizedPairing_center_lambda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.odd_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.center_restrict_pure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion.api
public noncomputable section


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over
local notation "L[" X "," I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- Restricting a center Gysin class arising from a single ordinary degree to
infinity and integrating gives its original center integral. -/
@[blueprint "HodgeAtoms.masterComponentIntegralX_center_ordinary"]
theorem masterComponentIntegralX_center_ordinary :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ k : ℕ, k ≤ 2 * TopologicalSpace.dim I.subscheme →
      ∀ a : (TopCat.of (ComplexPoint Zc[X.over, I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k,
      let c := ordinaryToBorelCohomology (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl)
        (DirectSum.of (fun j : ℕ =>
          ((TopCat.of (ComplexPoint Zc[X.over, I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k a)
      masterComponentIntegralZ X I
            (borelLoopToRational (ComplexPoint Zc[X.over, I]) (Polynomial.C c)) =
          masterComponentIntegralX X
            (borelLoopToRational (ComplexPoint X.over) (Polynomial.C
              ((masterBorelRestriction (R := ℂ) X.over I g
                ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2 c)).1))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  let n := TopologicalSpace.dim X.scheme
  let m := TopologicalSpace.dim I.subscheme
  letI : SmoothOfRelativeDimension n X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : SmoothOfRelativeDimension m (Zc[X.over, I]).hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  letI : IsProjective (Zc[X.over, I]).hom := by
    obtain ⟨pres⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := pres.isClosedImmersion
    exact ⟨⟨{ ambientDimension := pres.ambientDimension
              immersion := I.subschemeι ≫ pres.immersion
              immersion_toBase := by rw [Category.assoc, pres.immersion_toBase]; rfl }⟩⟩
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts m (ComplexPoint Zc[X.over, I])
  let oX := complexChartTauOrientationData n (ComplexPoint X.over)
  let oZ := complexChartTauOrientationData m (ComplexPoint Zc[X.over, I])
  intro k hk a
  let x := DirectSum.of (fun j : ℕ =>
    ((TopCat.of (ComplexPoint Zc[X.over, I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k a
  let c := ordinaryToBorelCohomology (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) x
  let V := (masterBorelRestriction (R := ℂ) X.over I g
    ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2 c)).1
  have hc : ∃ b, c = DirectSum.lof ℂ ℕ (fun j : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Zc[X.over, I]) j : Type)) k b := by
    simp only [DirectSum.lof_eq_of]
    exact ⟨_, ordinaryToBorelCohomology_apply_of _ (fun _ _ => rfl) k a⟩
  obtain ⟨b, hb⟩ := hc
  by_cases ho : Odd k
  · have h := masterLocalizedPairing_center_lambda X I r hr hcodim g c
    rw [hb, masterBorelSupportGysin_snd_snd_odd_unit X I r hr hcodim g k ho b, mul_zero] at h
    rw [← hb] at h
    exact sub_eq_zero.mp h.symm
  have hv : V = DirectSum.of (fun j : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X.over) j : Type))
      (k + 2 * r) (V (k + 2 * r)) := by
    unfold V
    rw [hb]
    exact masterComponentIntegralX_center_pure X I r hr hcodim g k b
  have hd : n = m + r := dim_X_eq_dim_center_add X I r hcodim
  have hl : masterComponentIntegralZ X I
      (borelLoopToRational (ComplexPoint Zc[X.over, I]) (Polynomial.C c)) =
      algebraMap ℂ A (ordinaryComplexIntegral (ComplexPoint Zc[X.over, I]) (2 * m) oZ x) := by
    unfold c
    rw [borelLoopToRational_apply, ← (trivialActionLocalizedHom_spec _ (fun _ _ => rfl)).1]
    exact (masterComponentIntegralZ_trivialAction X I 1 x).trans (one_mul _)
  refine hl.trans ?_
  let L := ordinaryComplexIntegral (ComplexPoint X.over) (2 * n) oX
  have hz : ∀ {j : ℕ}, j ≠ 2 * n → ∀ y, L (DirectSum.of (fun i : ℕ =>
      ((TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i : Type)) j y) = 0 :=
    fun hj y => ordinaryComplexIntegral_of_ne _ _ oX hj y
  change k ≤ 2 * m at hk
  by_cases he : k = 2 * m
  · subst k
    rw [show 2 * m + 2 * r = 2 * n by omega] at hv
    have hspec := borelTrivialActionPolynomialEquiv_spec (ComplexPoint X.over) (fun _ _ => rfl)
    refine (congrArg (algebraMap ℂ A) (masterCenter_eval_zero_integral X I r hr hcodim g a)).trans ?_
    exact (trivialAction_localized_integral_pure_top (ComplexPoint X.over) (fun _ _ => rfl) n
      (masterComponentIntegralX X) L (masterComponentIntegralX_trivialAction X) hz
      _ hspec.1 hspec.2 V hv).symm
  · have hx : ordinaryComplexIntegral (ComplexPoint Zc[X.over, I]) (2 * m) oZ x = 0 :=
      ordinaryComplexIntegral_of_ne _ _ oZ he a
    rw [hx, map_zero]
    have hev : Even k := Nat.not_odd_iff_even.mp ho
    obtain ⟨j, hj⟩ := hev
    rw [show k + 2 * r = 2 * (j + r) by omega] at hv
    exact (trivialAction_localized_integral_pure_lt (ComplexPoint X.over) (fun _ _ => rfl) n
      (masterComponentIntegralX X) L (masterComponentIntegralX_trivialAction X) hz
      (j + r) (by omega) V hv).symm

end HodgeAtoms
