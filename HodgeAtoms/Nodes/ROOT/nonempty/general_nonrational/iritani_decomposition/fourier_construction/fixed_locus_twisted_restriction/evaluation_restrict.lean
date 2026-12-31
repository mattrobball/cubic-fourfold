module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
universe u

/-- The value of a morphism from a stack to a scheme is compatible with restriction. -/
@[blueprint "HodgeAtoms.stackMapToScheme_restrict"]
theorem stackMapToScheme_restrict {G : StackInGroupoids.{u}} {Y Z Z' : Scheme.{u}}
    (f : StackInGroupoids.Hom G (schemeStack Y)) (x : Z' ⟶ Z)
    (v : G.toSchPseudofunctor.obj ⟨op Z⟩) :
    ((f.app ⟨op Z'⟩).toFunctor.obj
      ((G.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj v)).down.as =
      x ≫ ((f.app ⟨op Z⟩).toFunctor.obj v).down.as :=
  hom_eq (yoneda.obj Y) ((f.naturality x.op.toLoc).hom.toNatTrans.app v)

/-- The value of a morphism from a stack to a scheme does not change under isomorphism. -/
theorem stackMapToScheme_iso {G : StackInGroupoids.{u}} {Y Z : Scheme.{u}}
    (f : StackInGroupoids.Hom G (schemeStack Y))
    {v v' : G.toSchPseudofunctor.obj ⟨op Z⟩} (e : v ≅ v') :
    ((f.app ⟨op Z⟩).toFunctor.obj v).down.as = ((f.app ⟨op Z⟩).toFunctor.obj v').down.as :=
  hom_eq (yoneda.obj Y) ((f.app ⟨op Z⟩).toFunctor.map e.hom)

end HodgeAtoms
