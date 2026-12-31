module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w v u

/-- The Picard stack of a derived object, computed from a cochain representative via
the good truncation in degrees zero and one. -/
@[blueprint "picard_stack_of_derived_complex"]
def picardStackOfDerivedComplex {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    [Abelian (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    (K : DerivedCategory (Sheaf J AddCommGrpCat.{w})) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat :=
  let representative : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ :=
    cast (by congr 1; exact Subsingleton.elim _ _)
      ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage K)
  picardStackOfComplex J representative

end HodgeAtoms.Stack
