module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_evaluation_faithful
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}


/-- The fixed fiber with its homs in the universe of scheme morphisms. -/
noncomputable def torusFixedFiberCat (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) (U : Over S) : Cat.{u, u + 1} := by
  letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  exact Cat.of (ShrinkHoms (HomotopyFixedFiber i.overTarget A U))


end HodgeAtoms
