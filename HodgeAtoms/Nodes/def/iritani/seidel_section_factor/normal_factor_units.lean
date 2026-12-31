module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom]
  (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
  [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (c : ℤ)

/-- The canonical central unit lifting the actual X normal Chern factor. -/
def seidelNormalFactorXUnit :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) :=
      trivialTorusAction_continuousSMul (ComplexPoint X)
    (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ :=
  (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec.unit

/-- Unfolding equation for the canonical X normal-factor unit. -/
theorem seidelNormalFactorXUnit_def :
    seidelNormalFactorXUnit X I r hr hcodim g c =
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec.unit := by
  rfl

/-- The canonical central unit lifting the actual ZNeg normal Chern factor. -/
def seidelNormalFactorZNegUnit :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ :=
  (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit

/-- Unfolding equation for the canonical ZNeg normal-factor unit. -/
theorem seidelNormalFactorZNegUnit_def :
    seidelNormalFactorZNegUnit X I r hr hcodim g c =
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit := by
  rfl

/-- The canonical central unit lifting the actual ZPos normal Chern factor. -/
def seidelNormalFactorZPosUnit :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ :=
  (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec.unit

/-- Unfolding equation for the canonical ZPos normal-factor unit. -/
theorem seidelNormalFactorZPosUnit_def :
    seidelNormalFactorZPosUnit X I r hr hcodim g c =
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec.unit := by
  rfl

/-- The canonical central unit lifting the actual Xt normal Chern factor. -/
def seidelNormalFactorXtUnit
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ))ˣ :=
  (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec.unit

/-- Unfolding equation for the canonical Xt normal-factor unit. -/
theorem seidelNormalFactorXtUnit_def :
    seidelNormalFactorXtUnit X I r hr hcodim g c =
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec.unit := by
  rfl

end HodgeAtoms
