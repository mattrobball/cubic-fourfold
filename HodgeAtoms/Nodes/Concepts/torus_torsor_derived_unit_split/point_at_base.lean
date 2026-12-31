module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Change the presentation of the base maps of a point while retaining
its precise factorization through the given endpoint identifications. -/
theorem torsor_chart_point_at_base {S U B : Type*} [Category* S] [Category* U] [Category* B]
    {I J : Type*} {e : S ⥤ B} {v : U ⥤ B} (s : I → S) (t : J → U)
    {A : I → B} {C : J → B}
    (l : ∀ p, A p ≅ e.obj (s p)) (k : ∀ w, C w ≅ v.obj (t w))
    (y : CategoricalPullback e v) {p p' : I} {w w' : J}
    (hp : p = p') (hw : w = w')
    (i : A p ≅ C w) (m : A p' ⟶ C w') (hm : HEq m i.hom)
    (hi : y = ⟨s p, t w, (l p).symm ≪≫ i ≪≫ k w⟩) :
    ∃ i' : A p' ≅ C w', i'.hom = m ∧
      y = ⟨s p', t w', (l p').symm ≪≫ i' ≪≫ k w'⟩ := by
  subst p' w'
  exact ⟨i, (eq_of_heq hm).symm, hi⟩

end HodgeAtoms.Stack
