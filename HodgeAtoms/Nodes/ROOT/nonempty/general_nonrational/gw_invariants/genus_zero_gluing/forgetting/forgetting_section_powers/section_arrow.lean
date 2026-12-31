module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public section
open CategoryTheory

namespace HodgeAtoms.Stack

/-- Pulling back along a section of a faithful functor preserves
bijectivity on the hom sets between objects in the pullback. -/
theorem twoFiberProduct_section_arrow {M N C D : Type*}
    [Category M] [Category N] [Category C] [Category D]
    (s : M ⥤ N) (q : N ⥤ M) (d : D ⥤ N) (R : D ⥤ C)
    [q.Faithful] (h : s ⋙ q ≅ 𝟭 M)
    (x y : Limits.CategoricalPullback s d)
    (b : Function.Bijective (fun a : x.snd ⟶ y.snd => R.map a)) :
    Function.Bijective (fun a : x ⟶ y => R.map a.snd) := by
  have := Functor.Full.of_comp_faithful_iso h
  have := Functor.Faithful.of_comp_iso h
  let g := Limits.CategoricalPullback.π₂ s d
  exact b.comp (show Function.Bijective (fun a : x ⟶ y => g.map a) from
    ⟨g.map_injective,g.map_surjective⟩)

end HodgeAtoms.Stack
