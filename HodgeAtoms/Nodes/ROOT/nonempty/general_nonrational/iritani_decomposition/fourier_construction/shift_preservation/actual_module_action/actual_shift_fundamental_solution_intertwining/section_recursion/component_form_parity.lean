module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form.api
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.graded_recovery

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The fixed-component integrals with the parity operator applied to a first class of known parity:
the operator comes out as a sign. -/
@[blueprint "HodgeAtoms.seidelComponentForm_parity"]
theorem seidelComponentForm_parity (k : ℤ) :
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
    let Xf := seidelNormalFactorXUnit X.over I r hr hcodim g
    let Zn := seidelNormalFactorZNegUnit X.over I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    let res := masterBorelRestrictionHom X.over I g
    ∀ (t m : ℕ) (n : ℤ) (x y : L[X, I]), (Even n ↔ Even m) →
      x ∈ localizedBorelLoopDegree F[X, I] ℂ n → ∀ j,
      (![masterComponentIntegralX X
          ((localizedBorelLoopParity (ComplexPoint X.over))^[t] (res x).1 * (if k = -1 then ((Xf 0 * Xf (-1))⁻¹).val.val else 1) *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1)),
        masterComponentIntegralZ X I
          ((localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))^[t] (res x).2.1 * (if k = -1 then ((Zn 0 * Zn (-1))⁻¹).val.val else ((Zp 0 * Zp (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1)),
        masterComponentIntegralXt X I
          ((localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))^[t] (res x).2.2 * (if k = -1 then 1 else ((Tf 0 * Tf (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2))] : Fin 3 → A) j =
        (-1 : A) ^ (m * t) * seidelComponentForm X I r hr hcodim g k x y j := by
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
  intro Xf Zn Zp Tf res t m n x y hnm hx j
  have iter : ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (v : LocalizedBorelLoopCohomology Y ℂ), v ∈ localizedBorelLoopDegree Y ℂ n →
      (localizedBorelLoopParity Y)^[t] v = ((-1 : A) ^ (m * t)) • v := by
    intro Y _ _ _ v hv
    have one : localizedBorelLoopParity Y v = ((-1 : A) ^ m) • v := by
      rw [localizedBorelLoopParity_of_mem_degree Y n v hv]
      by_cases hn : Even n
      · rw [if_pos hn, (hnm.mp hn).neg_one_pow, one_smul]
      · rw [if_neg hn, (Nat.not_even_iff_odd.mp (fun h => hn (hnm.mpr h))).neg_one_pow]
        exact (neg_one_smul A v).symm
    clear hx
    induction t with
    | zero => rw [Function.iterate_zero, id_eq, Nat.mul_zero, pow_zero, one_smul]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, one, smul_smul, ← pow_add, Nat.mul_succ]
  have deg : (res x).1 ∈ localizedBorelLoopDegree (ComplexPoint X.over) ℂ n ∧
      (res x).2.1 ∈ localizedBorelLoopDegree (ComplexPoint Zc[X.over, I]) ℂ n ∧
      (res x).2.2 ∈ localizedBorelLoopDegree (ComplexPoint Blc[X.over, I]) ℂ n := by
    rw [show res x = _ from masterBorelRestrictionHom_apply X.over I g x]
    exact ⟨localizedBorelPullback_mem_degree _ _ n x hx,
      localizedBorelPullback_mem_degree _ _ n x hx,
      localizedBorelPullback_mem_degree _ _ n x hx⟩
  have h0 := iter _ _ deg.1
  have h1 := iter _ _ deg.2.1
  have h2 := iter _ _ deg.2.2
  rw [seidelComponentForm_eq]
  fin_cases j
  · exact (congrArg (fun v => masterComponentIntegralX X (v * _ * _)) h0).trans (by
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]; rfl)
  · exact (congrArg (fun v => masterComponentIntegralZ X I (v * _ * _)) h1).trans (by
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]; rfl)
  · exact (congrArg (fun v => masterComponentIntegralXt X I (v * _ * _)) h2).trans (by
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]; rfl)

end HodgeAtoms
