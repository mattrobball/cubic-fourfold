module

public import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom
import all HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Universal closedness is closedness on points after each scheme base change. -/
theorem isUniversallyClosedHom_iff {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : F ⟶ yoneda.obj T) :
    IsUniversallyClosedHom q ↔ ∀ (V : Scheme.{u}) (s : V ⟶ T),
      IsClosedMap (Points.map (pullback.snd q (yoneda.map s))) :=
  Iff.rfl

end HodgeAtoms.Stack
