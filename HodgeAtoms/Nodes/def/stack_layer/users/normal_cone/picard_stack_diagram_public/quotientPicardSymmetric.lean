module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v u' v' w

section QuotientStructures

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]


/-- The symmetric structures on the fibres of the quotient of the arrow. -/
abbrev quotientPicardSymmetric (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    (U : LocallyDiscrete Cᵒᵖ) :=
  Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J d.left d.right d.hom)) U.as.unop


end QuotientStructures


namespace PicardStackDiagram









end PicardStackDiagram

section QuotientRestriction



end QuotientRestriction

end HodgeAtoms.Stack
