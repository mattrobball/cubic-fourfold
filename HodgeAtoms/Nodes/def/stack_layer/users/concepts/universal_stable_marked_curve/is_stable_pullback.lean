module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent

/-! # Pullback-stability projection of a universal stable marked curve -/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack.universalStableMarkedCurve

universe u

/-- Every pullback of the underlying marked family of a universal stable marked curve is stable. -/
@[blueprint "universal_stable_marked_curve_is_stable_pullback"]
theorem isStable_pullback {S : Scheme.{u}} {M : Over S} {r : ℕ}
    (U : universalStableMarkedCurve M r) (T : Over S) (a : T ⟶ M) :
    TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap
      (((markedMapSlicePseudofunctor (𝟙 S) r).map a.op.toLoc).toFunctor.obj
        U.family.obj).of.obj :=
  (((stableMapSlicePseudofunctor (𝟙 S) r).map a.op.toLoc).toFunctor.obj U.family).property

end HodgeAtoms.Stack.universalStableMarkedCurve
