module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Limits
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The germ represented by the zero section over the whole point space. -/
@[blueprint "stack_zero_rational_section"]
def zeroRationalSection (X : StackInGroupoids.{u})
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :
    rationalSection X M :=
  let zeroFamily {J : Type _} [Category J] (G : J ⥤ AddCommGrpCat.{u + 1}) :
      (G ⋙ forget AddCommGrpCat).sections :=
    let F := G ⋙ forget₂ AddCommGrpCat AddGrpCat
    letI := AddGrpCat.sectionsAddGroup F
    (0 : (F ⋙ forget AddGrpCat).sections)
  rationalSection.mk (rationalSectionRepresentative.mk
    ⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X),
      @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X)⟩
    (zeroFamily ((ObjectProperty.ι _).op ⋙ M.val.presheaf)))

end HodgeAtoms.Stack
