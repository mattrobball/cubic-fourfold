module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.LineBundle.Dual

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open MonoidalCategory MonoidalClosed

/-- The dual of the ideal of an effective Cartier divisor is finitely presented. -/
theorem cartierDual_isFinitePresentation {X : Scheme.{u}} {I : X.IdealSheafData}
    (h : I.IsEffectiveCartier) :
    ((ihom I.sheaf).obj (𝟙_ X.Modules)).IsFinitePresentation := by
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨I.sheaf, h.isInvertible_sheaf⟩
  have hL := L.dual.isFinitePresentation_obj
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj] at hL
  exact hL

end HodgeAtoms.Stack
