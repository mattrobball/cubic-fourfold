module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_integrals
import Mathlib.Algebra.BigOperators.Fin
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}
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
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable


set_option linter.style.haveILetI false
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The negative rational shift pairing is the translation by minus one of
the sum of ordered, signed fixed-component integrals. -/
theorem masterRationalShiftComp_neg_one_integrals
    (ω : AmpleRealDivisorClass (W[X, I]).scheme) (d : Index → ℕ) :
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
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    let coord (e : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let δ (j : Fin 3) : MasterCurveCoordinate N₁[X.over] := MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass (label j) 1

    let exp (m : BulkMonomial[d]) := bulkIndexExponent (d := d) m
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    let res := masterBorelRestrictionHom X.over I g
    let J (n : ℕ) (x y : L[X, I]) : Fin 3 → A :=
      ![masterComponentIntegralX X
          ((localizedBorelLoopParity (ComplexPoint X.over))^[n] (res x).1 * 1 *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) 1
              (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1)),
        masterComponentIntegralZ X I
          ((localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))^[n] (res x).2.1 * ((Zp 0 * Zp (-1))⁻¹).val.val *
            localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) 1
              (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1)),
        masterComponentIntegralXt X I
          ((localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))^[n] (res x).2.2 * ((Tf 0 * Tf (-1))⁻¹).val.val *
            localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) 1
              (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2))]
    ∀ (u v : D[X, I] → BulkMonomial[d] → L[X, I]) (q : D[X, I]) (m : BulkMonomial[d]),
    bulkPairingConvolution d (masterLocalizedPairing X I r hr hcodim g)
      ((localizedBorelLoopParity F[X, I]).toLinearMap.restrictScalars ℂ)
      (localizedBorelLoopFlip F[X, I]).toLinearMap
      (masterRationalShiftComp X I r hr hcodim g d (-1) u) v q m =
    homogeneousParameterTranslationAlgEquiv ℂ (-1) (
    ∑ j, ∑ᶠ t : (BulkMonomial[d] × BulkMonomial[d]) × (D[X, I] × D[X, I]),
      if exp t.1.1 + exp t.1.2 = exp m ∧ coord t.2.1 + coord t.2.2 =
          coord q - coord (masterRationalInfinityLine X I r hr hcodim g) - δ j then
        (bulkKoszulSign (fun i => (d i : ℤ))
          ((exp t.1.1).toMultiset.sort (· ≤ ·) ++
            (exp t.1.2).toMultiset.sort (· ≤ ·)).get : A) *
        J t.1.2.2.card (u t.2.1 t.1.1) (v t.2.2 t.1.2) j
      else 0) := by
  classical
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
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  refine fun u v q m => ?_
  let τ := homogeneousParameterTranslationAlgEquiv ℂ (-1)
  have hmap {α : Type} (f : α → A) : τ (∑ᶠ a, f a) = ∑ᶠ a, τ (f a) :=
    AddMonoidHom.map_finsum_of_injective τ.toAlgHom.toLinearMap.toAddMonoidHom τ.injective f
  rw [masterRationalShiftComp_neg_one_pairing_finsum X I r hr hcodim g ω, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hmap]
  refine finsum_congr fun t => ?_
  split
  · rw [map_mul, map_intCast]
    refine congrArg (_ * ·) ?_
    rw [masterBulkShiftComponent_parity X I r hr hcodim g ω (-1) j]
    let x := u t.2.1 t.1.1
    let y := v t.2.2 t.1.2
    let n := t.1.2.2.card
    have hp {B : Type} [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
        (f : C(B, F[X, I])) (hf : ∀ t : ℂˣ, ∀ b, f (t • b) = t • f b) :
        localizedBorelPullback (R := ℂ) f hf ((localizedBorelLoopParity F[X, I])^[n] x) =
          (localizedBorelLoopParity B)^[n] (localizedBorelPullback (R := ℂ) f hf x) :=
      Function.Semiconj.iterate_right (f := localizedBorelPullback (R := ℂ) f hf)
        (ga := localizedBorelLoopParity F[X, I]) (gb := localizedBorelLoopParity B)
        (fun w => (localizedBorelLoopParity_pullback B f hf w).symm) n x
    fin_cases j
    · refine (masterLocalizedPairing_neg_X X I r hr hcodim g
        ((localizedBorelLoopParity F[X, I])^[n] x) (localizedBorelLoopFlip F[X, I] y)).trans ?_
      have hp' : (masterBorelRestrictionHom X.over I g ((localizedBorelLoopParity F[X, I])^[n] x)).1 =
          (localizedBorelLoopParity (ComplexPoint X.over))^[n] (masterBorelRestrictionHom X.over I g x).1 := by
        have h1 := masterBorelRestrictionHom_apply X.over I g ((localizedBorelLoopParity F[X, I])^[n] x)
        have h2 := masterBorelRestrictionHom_apply X.over I g x
        erw [h1, h2]
        exact hp _ _
      have hf' : (masterBorelRestrictionHom X.over I g (localizedBorelLoopFlip F[X, I] y)).1 =
          localizedBorelLoopFlip (ComplexPoint X.over) (masterBorelRestrictionHom X.over I g y).1 := by
        have h1 := masterBorelRestrictionHom_apply X.over I g (localizedBorelLoopFlip F[X, I] y)
        have h2 := masterBorelRestrictionHom_apply X.over I g y
        erw [h1, h2]
        exact (localizedBorelLoopFlip_pullback _ _ _ y).symm
      rw [hp', hf']
      rfl
    · refine (masterLocalizedPairing_neg_Z X I r hr hcodim g
        ((localizedBorelLoopParity F[X, I])^[n] x) (localizedBorelLoopFlip F[X, I] y)).trans ?_
      have hp' : (masterBorelRestrictionHom X.over I g ((localizedBorelLoopParity F[X, I])^[n] x)).2.1 =
          (localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))^[n] (masterBorelRestrictionHom X.over I g x).2.1 := by
        have h1 := masterBorelRestrictionHom_apply X.over I g ((localizedBorelLoopParity F[X, I])^[n] x)
        have h2 := masterBorelRestrictionHom_apply X.over I g x
        erw [h1, h2]
        exact hp _ _
      have hf' : (masterBorelRestrictionHom X.over I g (localizedBorelLoopFlip F[X, I] y)).2.1 =
          localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (masterBorelRestrictionHom X.over I g y).2.1 := by
        have h1 := masterBorelRestrictionHom_apply X.over I g (localizedBorelLoopFlip F[X, I] y)
        have h2 := masterBorelRestrictionHom_apply X.over I g y
        erw [h1, h2]
        exact (localizedBorelLoopFlip_pullback _ _ _ y).symm
      rw [hp', hf']
      rfl
    · refine (masterLocalizedPairing_neg_Xt X I r hr hcodim g
        ((localizedBorelLoopParity F[X, I])^[n] x) (localizedBorelLoopFlip F[X, I] y)).trans ?_
      have hp' : (masterBorelRestrictionHom X.over I g ((localizedBorelLoopParity F[X, I])^[n] x)).2.2 =
          (localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))^[n] (masterBorelRestrictionHom X.over I g x).2.2 := by
        have h1 := masterBorelRestrictionHom_apply X.over I g ((localizedBorelLoopParity F[X, I])^[n] x)
        have h2 := masterBorelRestrictionHom_apply X.over I g x
        erw [h1, h2]
        exact hp _ _
      have hf' : (masterBorelRestrictionHom X.over I g (localizedBorelLoopFlip F[X, I] y)).2.2 =
          localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (masterBorelRestrictionHom X.over I g y).2.2 := by
        have h1 := masterBorelRestrictionHom_apply X.over I g (localizedBorelLoopFlip F[X, I] y)
        have h2 := masterBorelRestrictionHom_apply X.over I g y
        erw [h1, h2]
        exact (localizedBorelLoopFlip_pullback _ _ _ y).symm
      rw [hp', hf']
      rfl
  · exact (map_zero τ).symm

end HodgeAtoms
