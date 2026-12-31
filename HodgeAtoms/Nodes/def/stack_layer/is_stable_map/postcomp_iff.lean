module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent

/-!
# Stability is unchanged by a change of target along a preimmersion
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Postcomposing a prestable map with a preimmersion of targets over the base `S` (for instance
an isomorphism or a closed immersion) does not change stability. -/
@[blueprint "def.stack_layer.is_stable_map.postcomp_iff"]
theorem isStableMap_postcomp_iff {V W S : Scheme.{u}} {q : V ⟶ S} {r : W ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (h : V ⟶ W) [IsPreimmersion h] (hh : h ≫ r = q) :
    PrestableMap.IsStableMap (F.postcomp h hh) ↔ PrestableMap.IsStableMap F := by
  have : UniversallyInjective h := inferInstance
  exact F.isStableMap_postcomp_iff h hh

end HodgeAtoms
