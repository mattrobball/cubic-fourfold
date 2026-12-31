module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-! # Replacing an edge of a 2-Cartesian square by an isomorphic morphism -/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Transporting a 2-Cartesian square along 2-isomorphisms of its top and bottom
morphisms gives a 2-Cartesian square over the new top and bottom morphisms. -/
theorem isTwoCartesian_of_iso_top_bot
    {A B C D : StackInGroupoids.{u}}
    {top top' : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {left : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {right : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {bot bot' : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (eTop : top ≅ top') (eBot : bot ≅ bot')
    (h : IsTwoCartesian top left right bot) :
    IsTwoCartesian top' left right bot' := by
  classical
  obtain ⟨⟨hB, hD, hC, P, k, l, β, hβ⟩, hP, hk, hl⟩ := h
  change P = A.toSchPseudofunctor at hP; subst P
  change HEq k top at hk; change HEq l left at hl
  cases eq_of_heq hk; cases eq_of_heq hl
  let cell' : top' ≫ right ≅ left ≫ bot' :=
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eTop.symm right).trans
      (β.trans (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) left eBot))
  refine ⟨{
    isGroupoidValued_source := hB
    isGroupoidValued_target := hD
    isGroupoidValued_base := hC
    apex := A.toSchPseudofunctor
    fst := top'
    snd := left
    comm := cell'
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  let eTop_t : (top.app t).toFunctor ≅ (top'.app t).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eTop t)
  let eBot_t : (bot.app t).toFunctor ≅ (bot'.app t).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eBot t)
  let F := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
    (top.app t).toFunctor (left.app t).toFunctor (right.app t).toFunctor (bot.app t).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t))
  let F' := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
    (top'.app t).toFunctor (left.app t).toFunctor (right.app t).toFunctor (bot'.app t).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell' t))
  let G : CategoricalPullback (right.app t).toFunctor (bot.app t).toFunctor ⥤
      CategoricalPullback (right.app t).toFunctor (bot'.app t).toFunctor :=
    { obj := fun z => ⟨z.fst, z.snd, z.iso ≪≫ eBot_t.app z.snd⟩
      map := fun {X Y} k => ⟨k.fst, k.snd, by
        change (right.app t).toFunctor.map k.fst ≫ (Y.iso.hom ≫ eBot_t.hom.app Y.snd) =
          (X.iso.hom ≫ eBot_t.hom.app X.snd) ≫ (bot'.app t).toFunctor.map k.snd
        simp only [Category.assoc]
        rw [← eBot_t.hom.naturality k.snd, ← Category.assoc, k.w, Category.assoc]⟩ }
  let Ginv : CategoricalPullback (right.app t).toFunctor (bot'.app t).toFunctor ⥤
      CategoricalPullback (right.app t).toFunctor (bot.app t).toFunctor :=
    { obj := fun z => ⟨z.fst, z.snd, z.iso ≪≫ (eBot_t.app z.snd).symm⟩
      map := fun {X Y} k => ⟨k.fst, k.snd, by
        change (right.app t).toFunctor.map k.fst ≫ (Y.iso.hom ≫ eBot_t.inv.app Y.snd) =
          (X.iso.hom ≫ eBot_t.inv.app X.snd) ≫ (bot.app t).toFunctor.map k.snd
        simp only [Category.assoc]
        rw [← eBot_t.inv.naturality k.snd, ← Category.assoc, k.w, Category.assoc]⟩ }
  have : G.IsEquivalence :=
    (CategoryTheory.Equivalence.mk G Ginv
      (NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by simp [G, Ginv]))
        (fun _ => by apply CategoricalPullback.hom_ext <;> simp [G, Ginv]))
      (NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by simp [G, Ginv]))
        (fun _ => by apply CategoricalPullback.hom_ext <;> simp [G, Ginv]))).isEquivalence_functor
  have : F.IsEquivalence := hβ b
  let eFG : F ⋙ G ≅ F' := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (eTop_t.app x) (Iso.refl _) (by
      have hcell' : (F'.obj x).iso.hom =
          (right.app t).toFunctor.map (eTop_t.inv.app x) ≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)).hom.app x ≫
              eBot_t.hom.app ((left.app t).toFunctor.obj x) := by
        dsimp [F', Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison, cell',
          eTop_t, eBot_t, Pseudofunctor.StrongTrans.isoApp, Cat.Hom.toNatIso]
        simp
        rfl
      have h1 : (right.app t).toFunctor.map (eTop_t.hom.app x) ≫
          (right.app t).toFunctor.map (eTop_t.inv.app x) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, eTop_t.hom_inv_id_app,
          CategoryTheory.Functor.map_id]
      have h2 : (right.app t).toFunctor.map (eTop_t.hom.app x) ≫ (F'.obj x).iso.hom =
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)).hom.app x ≫
            eBot_t.hom.app ((left.app t).toFunctor.obj x) :=
        (congrArg ((right.app t).toFunctor.map (eTop_t.hom.app x) ≫ ·) hcell').trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))
      change (right.app t).toFunctor.map (eTop_t.hom.app x) ≫ (F'.obj x).iso.hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)).hom.app x ≫
          eBot_t.hom.app ((left.app t).toFunctor.obj x)) ≫ (bot'.app t).toFunctor.map (𝟙 _)
      exact h2.trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id (bot'.app t).toFunctor _).symm))))
    (fun f => by
      apply CategoricalPullback.hom_ext
      · exact eTop_t.hom.naturality f
      · simp [F, F', G])
  exact Functor.isEquivalence_of_iso eFG

/-- Transporting a 2-Cartesian square along an isomorphism of its bottom morphism
gives a 2-Cartesian square over the new bottom morphism. -/
@[blueprint "is_two_cartesian_iso_bottom"]
theorem isTwoCartesian_of_iso_bottom {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom bottom' : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (e : bottom ≅ bottom') (h : IsTwoCartesian top left right bottom) :
    IsTwoCartesian top left right bottom' :=
  isTwoCartesian_of_iso_top_bot (Iso.refl _) e h

end HodgeAtoms.Stack
