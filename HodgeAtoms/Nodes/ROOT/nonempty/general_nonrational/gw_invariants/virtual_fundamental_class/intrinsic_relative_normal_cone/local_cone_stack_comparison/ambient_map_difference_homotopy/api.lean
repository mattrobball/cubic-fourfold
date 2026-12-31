module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "PB" f:arg => Scheme.Modules.pullback f
local notation "PBComp" f:arg g:arg => Scheme.Modules.pullbackComp f g

/-- The pulled-back ambient differential is the composite of the pullback
composition isomorphism, the congruence isomorphism for the square, the inverse
pullback composition isomorphism, and the pullback of the given map. -/
theorem pullbackAmbientDifferential_eq {P P' U U' : Scheme.{0}}
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    (sq : i' ≫ q = h ≫ i) (Ω : P.Modules) (Ω' : P'.Modules)
    (Ωmap : (PB q).obj Ω ⟶ Ω') :
    pullbackAmbientDifferential i i' h q sq Ω Ω' Ωmap =
      (PBComp h i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr sq.symm).hom.app Ω ≫
        (PBComp i' q).inv.app Ω ≫ (PB i').map Ωmap := by
  rfl

end HodgeAtoms.Stack
