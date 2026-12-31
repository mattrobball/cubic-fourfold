module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.component_apply.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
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


/-- Move the central multiplier to the section factor without exchanging
the two end classes. -/
theorem seidelSectionProduct_central {R : Type} [Ring R] (c e : Subring.center R)
    (u v : R) : c.val * u * v * e.val = u * (c.val * e.val) * v := by
  rw [← (Subring.mem_center_iff.mp c.property u), mul_assoc (u * c.val),
    Subring.mem_center_iff.mp e.property v, ← mul_assoc, mul_assoc u c.val e.val]

/-- Pairing the negative X component is the translated two-end integral. -/
theorem masterLocalizedPairing_neg_X :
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
    ∀ u v : L[X, I],
      masterLocalizedPairing X I r hr hcodim g
          (masterBulkShiftComponentX X I r hr hcodim g (-1) u) v =
        homogeneousParameterTranslationAlgEquiv ℂ (-1) (masterComponentIntegralX X
          ((masterBorelRestrictionHom X.over I g u).1 * 1 *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) 1
              (masterBorelRestrictionHom X.over I g v).1)) := by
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
  refine fun u v => ?_
  let eRes := masterBorelRestrictionEquiv X.over I r hr hcodim g
  have hinv : ∀ w, masterBorelRestrictionHom X.over I g (eRes.symm w) = w := by
    intro w
    rw [← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g (eRes.symm w)]
    exact eRes.apply_symm_apply _
  have ht := trivialActionLocalizedHom_spec (ComplexPoint X.over) (fun _ _ => rfl)
  have hs := seidelNegSectionFactor_translate_X X.over I r hr hcodim g
  rw [masterLocalizedPairing_apply, masterBulkShiftComponentX_eval, hinv,
    ← masterComponentIntegralX_translate,
    map_mul (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) (-1)),
    map_mul (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) (-1)), ht.2.2.2.2.1,
    neg_add_cancel, ht.2.2.2.1, hs]
  simp only [zero_mul, map_zero, add_zero]
  rw [← funext (seidelNormalFactorXUnit_def X.over I r hr hcodim g)]
  apply congrArg (masterComponentIntegralX X)
  exact seidelSectionProduct_central _ _ _ _

/-- Pairing the negative Z component is the translated two-end integral. -/
theorem masterLocalizedPairing_neg_Z :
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
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    ∀ u v : L[X, I],
      masterLocalizedPairing X I r hr hcodim g
          (masterBulkShiftComponentZ X I r hr hcodim g (-1) u) v =
        homogeneousParameterTranslationAlgEquiv ℂ (-1) (masterComponentIntegralZ X I
          ((masterBorelRestrictionHom X.over I g u).2.1 * (((Zp 0 * Zp (-1))⁻¹).1.1) *
            localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) 1
              (masterBorelRestrictionHom X.over I g v).2.1)) := by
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
  refine fun u v => ?_
  let eRes := masterBorelRestrictionEquiv X.over I r hr hcodim g
  have hinv : ∀ w, masterBorelRestrictionHom X.over I g (eRes.symm w) = w := by
    intro w
    rw [← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g (eRes.symm w)]
    exact eRes.apply_symm_apply _
  have ht := trivialActionLocalizedHom_spec (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl)
  have hs := seidelNegSectionFactor_translate_Z X.over I r hr hcodim g
  rw [masterLocalizedPairing_apply, masterBulkShiftComponentZ_eval, hinv,
    ← masterComponentIntegralZ_translate,
    map_mul (localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) (-1)),
    map_mul (localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) (-1)), ht.2.2.2.2.1,
    neg_add_cancel, ht.2.2.2.1, hs]
  simp only [zero_mul, map_zero, add_zero, zero_add, neg_neg]
  rw [← funext (seidelNormalFactorZNegUnit_def X.over I r hr hcodim g),
    ← funext (seidelNormalFactorZPosUnit_def X.over I r hr hcodim g)]
  apply congrArg (masterComponentIntegralZ X I)
  have two {R : Type} [Ring R] (c d e : Subring.center R) (x y : R) :
      c.val * d.val * x * y * e.val = x * (c.val * d.val * e.val) * y :=
    seidelSectionProduct_central (c * d) e x y
  exact two _ _ _ _ _

/-- Pairing the negative Xt component is the translated two-end integral. -/
theorem masterLocalizedPairing_neg_Xt :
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
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    ∀ u v : L[X, I],
      masterLocalizedPairing X I r hr hcodim g
          (masterBulkShiftComponentXt X I r hr hcodim g (-1) u) v =
        homogeneousParameterTranslationAlgEquiv ℂ (-1) (masterComponentIntegralXt X I
          ((masterBorelRestrictionHom X.over I g u).2.2 * (((Tf 0 * Tf (-1))⁻¹).1.1) *
            localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) 1
              (masterBorelRestrictionHom X.over I g v).2.2)) := by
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
  refine fun u v => ?_
  let eRes := masterBorelRestrictionEquiv X.over I r hr hcodim g
  have hinv : ∀ w, masterBorelRestrictionHom X.over I g (eRes.symm w) = w := by
    intro w
    rw [← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g (eRes.symm w)]
    exact eRes.apply_symm_apply _
  have ht := trivialActionLocalizedHom_spec (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl)
  have hs := seidelNegSectionFactor_translate_Xt X.over I r hr hcodim g
  rw [masterLocalizedPairing_apply, masterBulkShiftComponentXt_eval, hinv,
    ← masterComponentIntegralXt_translate,
    map_mul (localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) (-1)),
    map_mul (localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) (-1)), ht.2.2.2.2.1,
    neg_add_cancel, ht.2.2.2.1, hs]
  simp only [zero_mul, map_zero, add_zero, zero_add, neg_neg]
  rw [← funext (seidelNormalFactorXtUnit_def X.over I r hr hcodim g)]
  apply congrArg (masterComponentIntegralXt X I)
  exact seidelSectionProduct_central _ _ _ _

end HodgeAtoms
