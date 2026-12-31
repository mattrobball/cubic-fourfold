module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-! # The morphism from the stack of a scheme given by an object of a fibre -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a pseudofunctor `G` on schemes, a scheme `Z` and an object `β` of the fibre `G(Z)`, the
strong transformation `h_Z ⟶ G` sending `s : b ⟶ Z` to the restriction `s^* β`. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation.point_trans"]
def pointTrans (G : SchPseudofunctor.{u}) (Z : Scheme.{u}) (β : G.obj ⟨op Z⟩) :
    (schemeStack Z).toSchPseudofunctor.StrongTrans G :=
  CategoryTheory.Pseudofunctor.yonedaPullbackObj.{u + 1} G Z β

end HodgeAtoms.Stack
