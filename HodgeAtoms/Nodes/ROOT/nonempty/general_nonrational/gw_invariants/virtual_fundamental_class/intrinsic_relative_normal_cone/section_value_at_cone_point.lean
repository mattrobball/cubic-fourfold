module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group

/-!
# The value of a section at a point of the relative spectrum of a symmetric algebra
-/

public noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The value of a global section of `N` at a point of the relative spectrum of its symmetric algebra. -/
@[blueprint "section_value_at_cone_point"]
def conePointSectionValue {U : Scheme.{u}} (N : QuasicoherentSheaf U) (T : Over U)
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj N)))) (w : Γ(N.obj, ⊤)) : Γ(T.left, ⊤) :=
  (relativeSpecSymmetricAlgebraPullbackHomEquiv N T x).app ⊤ (T.hom.pullbackSections N.obj ⊤ w)

end HodgeAtoms.Stack
