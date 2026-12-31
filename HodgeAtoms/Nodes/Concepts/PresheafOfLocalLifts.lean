module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Types.Basic

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- For a comparison `c : V ⟶ V'` between two diagrams and a map `f` from
`V` to the constant diagram at `Y`, the presheaf assigns to each object the
maps to `Y` from the larger diagram whose restriction along `c` is `f`.
Restrictions are precomposition with the maps of `V'`. -/
@[blueprint "change.f1fdffd0cbde5b8a27706b24"]
def presheafOfLocalLifts
    {I D : Type*} [Category I] [Category D] {V V' : I ⥤ D} {Y : D}
    (f : V ⟶ (Functor.const I).obj Y) (c : V ⟶ V') :
    Iᵒᵖ ⥤ Type _ where
  obj U := {g : V'.obj U.unop ⟶ Y // c.app U.unop ≫ g = f.app U.unop}
  map i := ↾fun g => ⟨V'.map i.unop ≫ g.1, by
    rw [← Category.assoc, ← c.naturality, Category.assoc, g.2, f.naturality]
    exact Category.comp_id _⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun g => Subtype.ext ?_
    change V'.map (𝟙 U.unop) ≫ g.1 = g.1
    simp only [Functor.map_id, Category.id_comp]
  map_comp i k := by
    refine ConcreteCategory.hom_ext _ _ fun g => Subtype.ext ?_
    change V'.map (k.unop ≫ i.unop) ≫ g.1 = V'.map k.unop ≫ V'.map i.unop ≫ g.1
    rw [Functor.map_comp, Category.assoc]

end HodgeAtoms
