module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The cocharacter homomorphism evaluated at a class is the master cocharacter of its
master curve coordinates. -/
theorem masterCocharacterHom_apply
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterCocharacterHom X I r hr hcodim g β =
      masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g β) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  unfold masterCocharacterHom
  rfl

end HodgeAtoms
