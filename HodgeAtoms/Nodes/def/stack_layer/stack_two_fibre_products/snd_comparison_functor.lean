module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u c d

set_option backward.isDefEq.respectTransparency false in
/-- The comparison functor at `b` from the pullback of `f` and `t ≫ g` to the pullback of
the second projection of the 2-fibre product of `f` and `g` and `t`. -/
def twoFibreProductSndComparisonFunctor
    {C : Type c} [Category.{d} C]
    {X S H K : Pseudofunctor.{d, u + 1, d, u + 1, c, u + 2}
      (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (f : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} X S)
    (g : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} H S)
    (t : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} K H)
    (b : Cᵒᵖ) :
    CategoricalPullback (f.app ⟨b⟩).toFunctor ((Pseudofunctor.StrongTrans.vcomp t g).app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor :=
  { obj := fun x =>
      { fst :=
          { fst := x.fst
            snd := (t.app ⟨b⟩).toFunctor.obj x.snd
            iso := x.iso }
        snd := x.snd
        iso := Iso.refl ((t.app ⟨b⟩).toFunctor.obj x.snd) }
    map := fun {x y} k =>
      { fst :=
          { fst := k.fst
            snd := (t.app ⟨b⟩).toFunctor.map k.snd
            w := k.w }
        snd := k.snd
        w := (Category.comp_id _).trans (Category.id_comp _).symm }
    map_id := fun x => by
      apply CategoricalPullback.hom_ext
      · apply CategoricalPullback.hom_ext
        · rfl
        · exact (t.app ⟨b⟩).toFunctor.map_id x.snd
      · rfl
    map_comp := fun k l => by
      apply CategoricalPullback.hom_ext
      · apply CategoricalPullback.hom_ext
        · rfl
        · exact (t.app ⟨b⟩).toFunctor.map_comp k.snd l.snd
      · rfl }

end HodgeAtoms.Stack
