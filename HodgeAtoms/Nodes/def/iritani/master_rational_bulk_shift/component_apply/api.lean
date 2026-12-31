module

public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import all HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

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
local notation "Zc[" X ", " I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X ", " I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ

/-- Unfolding evaluation of `masterBulkShiftComponentX` without extra parameters. -/
theorem masterBulkShiftComponentX_eval :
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
    ∀ (k : ℤ) (u : L[X, I]),
      masterBulkShiftComponentX X I r hr hcodim g k u =
        (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm (((iritaniChernMultiplier
          (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit)
          k).1.1) *
        localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
          ((masterBorelRestrictionHom X.over I g u).1), 0, 0) := by
  intro k u
  rfl

/-- Unfolding evaluation of `masterBulkShiftComponentZ` without extra parameters. -/
theorem masterBulkShiftComponentZ_eval :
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
    ∀ (k : ℤ) (u : L[X, I]),
      masterBulkShiftComponentZ X I r hr hcodim g k u =
        (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm (0,
          (((iritaniChernMultiplier
            (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
            (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit)
            k).1.1) *
          ((iritaniChernMultiplier
            (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
            (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit)
            (-k)).1.1)) *
          localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g u).2.1), 0) := by
  intro k u
  rfl

/-- Unfolding evaluation of `masterBulkShiftComponentXt` without extra parameters. -/
theorem masterBulkShiftComponentXt_eval :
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
    ∀ (k : ℤ) (u : L[X, I]),
      masterBulkShiftComponentXt X I r hr hcodim g k u =
        (masterBorelRestrictionEquiv X.over I r hr hcodim g).symm (0, 0,
          ((iritaniChernMultiplier
            (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ))
            (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit)
            (-k)).1.1) *
          localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g u).2.2)) := by
  intro k u
  rfl

end HodgeAtoms
