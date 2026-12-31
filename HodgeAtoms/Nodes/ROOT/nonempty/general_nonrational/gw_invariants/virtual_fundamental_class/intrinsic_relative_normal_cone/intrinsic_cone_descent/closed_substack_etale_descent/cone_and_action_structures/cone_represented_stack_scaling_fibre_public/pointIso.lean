module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

namespace RepresentedCone

attribute [local instance] CategoryTheory.uliftCategory

local notation "fibre(" W ", " T ")" => (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩

/-- In the fibre over `T` of the stack represented by `W`, an equality of the underlying
scheme morphisms `T ⟶ W` of `x` and `y` induces an isomorphism `x ≅ y`. -/
def pointIso {W T : Scheme.{u}} {x y : fibre(W, T)}
    (h : (x.down.as : T ⟶ W) = y.down.as) : x ≅ y :=
  ULift.upFunctor.mapIso (Discrete.eqToIso' h)









end RepresentedCone

end HodgeAtoms.Cones
