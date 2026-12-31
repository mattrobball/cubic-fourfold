module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Whiskering
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp

public section

open CategoryTheory

namespace HodgeAtoms

/-- The mate of a horizontally pasted pair of 2-squares, with its top and bottom edges corrected
by two isomorphisms `u` and `v`, read at a single object. -/
theorem mateEquiv_vpaste_app
    {A B C D E F : Type*} [Category A] [Category B] [Category C] [Category D]
    [Category E] [Category F]
    {Lf : A ⥤ B} {Rf : B ⥤ A} {Lq : C ⥤ D} {Rq : D ⥤ C}
    {Lr : E ⥤ F} {Rr : F ⥤ E}
    (adjF : Lf ⊣ Rf) (adjQ : Lq ⊣ Rq) (adjR : Lr ⊣ Rr)
    {g : A ⥤ C} {j : C ⥤ E} {k : B ⥤ D} {i : D ⥤ F}
    {jg : A ⥤ E} {ik : B ⥤ F}
    (u : jg ≅ g ⋙ j) (v : ik ≅ k ⋙ i)
    (alpha : g ⋙ Lq ⟶ Lf ⋙ k) (beta : j ⋙ Lr ⟶ Lq ⋙ i)
    (C : B) :
    (mateEquiv adjF adjR
      (Functor.whiskerRight u.hom Lr ≫
        ((Functor.whiskerLeft g beta ≫ Functor.whiskerRight alpha i :
          (g ⋙ j) ⋙ Lr ⟶ Lf ⋙ k ⋙ i)) ≫
        Functor.whiskerLeft Lf v.inv)).app C =
      u.hom.app (Rf.obj C) ≫
        j.map ((mateEquiv adjF adjQ alpha).app C) ≫
        (mateEquiv adjQ adjR beta).app (k.obj C) ≫
        Rr.map (v.inv.app C) := by
  have h := congrArg (fun η => η.app C)
    (Stacks.AlgebraicGeometry.mateEquiv_vpaste adjF adjQ adjR alpha beta u.hom v.inv)
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.assoc] using h

end HodgeAtoms
