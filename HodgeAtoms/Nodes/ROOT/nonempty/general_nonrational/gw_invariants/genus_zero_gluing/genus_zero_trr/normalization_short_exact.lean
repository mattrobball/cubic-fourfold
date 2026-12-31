module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u v

/-- If the top arrow in a pullback square in an abelian category is an epimorphism, the short
complex attached to the square is short exact. -/
theorem trr_normalization_shortExact
    {C : Type u} [Category.{v} C] [Abelian C]
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [Epi f] :
    h.shortComplex'.ShortExact := by
  refine ShortComplex.ShortExact.mk' h.exact_shortComplex' h.mono_shortComplex'_f ?_
  rw [CommSq.shortComplex'_g]
  infer_instance

end HodgeAtoms
