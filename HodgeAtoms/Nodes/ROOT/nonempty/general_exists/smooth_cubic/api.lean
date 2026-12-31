module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
import all HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
import all HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficients

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

-- The library topology on the projectivization is the one of its charts.
attribute [-instance] ComplexProjectiveSpace.instTopologicalSpace

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The Kähler form of a smooth cubic fourfold is the pullback of the normalized Fubini-Study form. -/
theorem kahlerForm_def : F.kahlerForm = TauCeti.SmoothForm.mpullback F.toProjective
    F.contMDiff_toProjective (normalizedFubiniStudyForm 5) := by
  rfl

/-- The form underlying the closed Kähler form of a smooth cubic fourfold. -/
theorem coe_closedKahlerForm : (F.closedKahlerForm : TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℝ 2) =
    F.kahlerForm := by
  rfl

/-- The form underlying the wedge product of two closed forms. -/
theorem coe_closedWedge {k l : ℕ} (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k)
    (b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points l) :
    (F.closedWedge b b' : TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℝ (k + l)) =
      TauCeti.SmoothForm.wedge b.1 b'.1 := by
  rfl

/-- The form underlying the square of the Kähler form. -/
theorem coe_kahlerSquare :
    (F.kahlerSquare : TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℝ 4) =
      TauCeti.SmoothForm.wedge F.kahlerForm F.kahlerForm := by
  rw [kahlerSquare_def]
  exact (F.coe_closedWedge _ _).trans (by rw [coe_closedKahlerForm])

end SmoothCubicEquation

end HodgeAtoms
