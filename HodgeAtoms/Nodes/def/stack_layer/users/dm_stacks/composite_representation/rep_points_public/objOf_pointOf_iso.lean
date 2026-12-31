module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

/-! # Isomorphism between `R.objOf (R.pointOf c)` and `c` -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a space representation `R` of the 2-fibre product of `f` and `t`, every fibrewise
pullback object `c` is isomorphic to `R.objOf (R.pointOf c)`. -/
theorem SpaceRep.objOf_pointOf_iso {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    {b : Scheme.{u}ᵒᵖ} (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    Nonempty (R.objOf (R.pointOf c) ≅ c) :=
  (R.pointOf_eq_iff).1 (R.pointOf_objOf _)

end HodgeAtoms.Stack
