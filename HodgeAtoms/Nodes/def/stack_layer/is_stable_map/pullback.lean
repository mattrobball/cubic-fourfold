module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent

/-!
# Stability survives base change
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The base change of a stable prestable map along any morphism `g : T ⟶ S` is stable. -/
@[blueprint "def.stack_layer.is_stable_map.pullback"]
theorem IsStableMap.pullback {V S T : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q n} (hF : PrestableMap.IsStableMap F) (g : T ⟶ S) : PrestableMap.IsStableMap (F.pullback g) :=
  hF.pullback g

end HodgeAtoms
