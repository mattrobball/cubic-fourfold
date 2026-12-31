module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- Projection and the comparison to the original construction are jointly faithful. -/
theorem grothendieckPrecomp_hom_ext {C D : Type*} [Category* C] [Category* D]
    (K : D ⥤ C) (F : LocallyDiscrete C ⥤ᵖ Cat)
    {x y : (K.toPseudofunctor.comp F).Grothendieck} (f g : x ⟶ y)
    (hb : f.base = g.base)
    (he : (grothendieckPrecomp K F).map f = (grothendieckPrecomp K F).map g) : f = g := by
  rcases f with ⟨a, p⟩
  rcases g with ⟨b, q⟩
  change a = b at hb
  subst b
  have hpq : p = q := eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj he).2
  subst q
  rfl

end HodgeAtoms.Stack
