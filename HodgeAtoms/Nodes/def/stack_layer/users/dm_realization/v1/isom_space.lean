module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The isomorphism presheaf `Isom_T(a, b)` of a representation of the diagonal

Split out of `dm_realization/v1.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory

/-- The relative isomorphism presheaf `Isom_T(a, b)` of two objects `a`, `b` of `G` over `T`, the
fibre of the diagonal `G ⟶ G × G` over `(a, b)`: the equalizer of the two projections to `h_T`
of a space representing the full iso-comma product `h_T ×_{a, G, b} h_T`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.isom_space"]
noncomputable def SpaceRep.isomSpace {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b) :
    SchemePresheaf.{u} :=
  equalizer R.toSource R.toBase

/-- The structure morphism `Isom_T(a, b) ⟶ h_T`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.isom_to_base"]
noncomputable def SpaceRep.isomToBase {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b) :
    R.isomSpace ⟶ yoneda.obj T :=
  equalizer.ι R.toSource R.toBase ≫ R.toBase

end HodgeAtoms.Stack
