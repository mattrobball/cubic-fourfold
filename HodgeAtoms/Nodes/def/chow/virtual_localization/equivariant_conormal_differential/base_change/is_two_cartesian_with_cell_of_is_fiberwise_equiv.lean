module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

set_option linter.style.haveILetI false in
/-- A 2-commutative square whose two vertical morphisms are fibrewise equivalences is
2-Cartesian for the given cell: the comparison functor to the categorical pullback is an
equivalence because one pullback projection is an equivalence and its composite with the
comparison is the other fibrewise equivalence. -/
theorem isTwoCartesianWithCell_of_isFiberwiseEquiv {F X F' X' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    {c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := F'.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (g.vcomp i) (i'.vcomp f)}
    (hg : g.IsFiberwiseEquiv) (hf : f.IsFiberwiseEquiv) :
    IsTwoCartesianWithCell i f g i' c := by
  let sq : HodgeAtoms.Stack.TwoCartesianSquare i f :=
  { isGroupoidValued_source := F.isGroupoid
    isGroupoidValued_target := X.isGroupoid
    isGroupoidValued_base := X'.isGroupoid
    apex := F'.toSchPseudofunctor
    fst := g
    snd := i'
    comm := c
    isEquivalence := fun b => by
      let Fb := (i.app ⟨b⟩).toFunctor
      let Gb := (f.app ⟨b⟩).toFunctor
      let fib := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        Fb Gb (F'.toSchPseudofunctor.obj ⟨b⟩)).obj
        ({ fst := (g.app ⟨b⟩).toFunctor
           snd := (i'.app ⟨b⟩).toFunctor
           iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨b⟩) } :
          CategoricalPullback.CatCommSqOver Fb Gb (F'.toSchPseudofunctor.obj ⟨b⟩))
      show fib.IsEquivalence
      letI : Gb.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff f).1 hf _
      letI : (CategoricalPullback.π₁ Fb Gb).IsEquivalence :=
        CategoricalPullback.isEquivalence_π₁ Fb Gb
      have hcomp : (fib ⋙ CategoricalPullback.π₁ Fb Gb).IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff g).1 hg _
      exact Functor.isEquivalence_of_comp_right fib (CategoricalPullback.π₁ Fb Gb) }
  exact IsTwoCartesianWithCell.of_square sq rfl HEq.rfl HEq.rfl HEq.rfl

end HodgeAtoms
