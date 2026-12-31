module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductCompMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductCompMap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Changing the first factor acts on the first component and keeps the gluing isomorphism. -/
theorem twoFibreProductCompMap_app_obj {X Y Z W : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    (t : StackInGroupoids.Hom W Z) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : Limits.CategoricalPullback ((p.vcomp q).app b).toFunctor (t.app b).toFunctor) :
    ((twoFibreProductCompMap p q t).app b).toFunctor.obj x =
      (show Limits.CategoricalPullback (q.app b).toFunctor (t.app b).toFunctor from
        ⟨(p.app b).toFunctor.obj x.fst, x.snd, x.iso⟩) := by
  rfl

end HodgeAtoms.Stack
