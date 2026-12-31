module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api

public section

open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
universe u

/-- A morphism of stacks over a scheme preserves the structure map of every object. -/
@[blueprint "HodgeAtoms.stackOverHom_base"]
theorem stackOverHom_base {B : Scheme.{u}} {G H : StackOver B} (p : StackOver.Hom G H)
    (Z : Scheme.{u}) (v : G.X.toSchPseudofunctor.obj ⟨op Z⟩) :
    ((H.toBase.app ⟨op Z⟩).toFunctor.obj ((p.left.app ⟨op Z⟩).toFunctor.obj v)).down.as =
      ((G.toBase.app ⟨op Z⟩).toFunctor.obj v).down.as :=
  p.str_app Z v

/-- The value of a morphism from a stack over a base to a scheme over this base, followed by the
structure map of the scheme, is the structure map of the object. -/
theorem stackOverHom_value_base {B : Scheme.{u}} {G : StackOver B} {Y : Over B}
    (p : StackOver.Hom G (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y)))
    (Z : Scheme.{u}) (v : G.X.toSchPseudofunctor.obj ⟨op Z⟩)
    (y : Z ⟶ Y.left) (hy : ((p.left.app ⟨op Z⟩).toFunctor.obj v).down.as = y) :
    y ≫ Y.hom = ((G.toBase.app ⟨op Z⟩).toFunctor.obj v).down.as := by
  subst hy
  exact p.str_app Z v

end HodgeAtoms
