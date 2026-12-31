module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_relation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Rational sections of a module on a stack

New-layer restatement (stacks in groupoids on all schemes of a universe `u`, no base) of the old
`rationalSection` (stated there for stacks over `Spec ℂ`; nothing in it uses the complex numbers).
-/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The rational sections of an `O_X`-module `F` on a stack in groupoids `X`: germs of sections
of `F` over the étale objects lying over dense open subsets of `|X|`, that is, representatives
modulo agreement after restriction to a common dense open subset. -/
@[blueprint "def.stack_layer.users.dm_stacks.rational_section"]
def rationalSection (X : StackInGroupoids.{u})
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) : Type (u + 1) :=
  Quot (rationalSectionGermRelation X F)

end HodgeAtoms.Stack
