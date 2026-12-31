module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option linter.style.haveILetI false in
/-- A 2-Cartesian square of stacks in groupoids stays 2-Cartesian after the two
projections from the apex are exchanged. -/
theorem isTwoCartesian_swap {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) :
    IsTwoCartesian left top bottom right := by
  obtain ⟨sq, hapex, hfst, hsnd⟩ := h
  refine ⟨{
      isGroupoidValued_source := sq.isGroupoidValued_base
      isGroupoidValued_target := sq.isGroupoidValued_target
      isGroupoidValued_base := sq.isGroupoidValued_source
      apex := sq.apex
      fst := sq.snd
      snd := sq.fst
      comm := sq.comm.symm
      isEquivalence := ?_ }, hapex, hsnd, hfst⟩
  intro b
  haveI := sq.isEquivalence b
  let Rb := (right.app ⟨b⟩).toFunctor
  let Bb := (bottom.app ⟨b⟩).toFunctor
  haveI : (CategoricalPullback.swap Rb Bb).IsEquivalence :=
    CategoricalPullback.isEquivalence_swap Rb Bb
  let Ab := sq.apex.obj ⟨b⟩
  let rightFun :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback Rb Bb Ab).obj
      { fst := (sq.fst.app ⟨b⟩).toFunctor
        snd := (sq.snd.app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩) }
  let leftFun :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback Bb Rb Ab).obj
      { fst := (sq.snd.app ⟨b⟩).toFunctor
        snd := (sq.fst.app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm.symm ⟨b⟩) }
  haveI : rightFun.IsEquivalence := sq.isEquivalence b
  -- `swap` is opaque, so compare with the same formula written out, then
  -- identify the two functors by `swap_obj` and `swap_map_heq`.
  let swapFun : ↑Ab ⥤ CategoricalPullback Bb Rb := {
    obj x := ⟨(rightFun.obj x).snd, (rightFun.obj x).fst, (rightFun.obj x).iso.symm⟩
    map f := ⟨(rightFun.map f).snd, (rightFun.map f).fst, (rightFun.map f).w'⟩
    map_id x := by
      apply CategoricalPullback.hom_ext <;> simp [rightFun.map_id]
    map_comp {x y z} f g := by
      apply CategoricalPullback.hom_ext <;> simp [rightFun.map_comp]
  }
  have hfun : rightFun ⋙ CategoricalPullback.swap Rb Bb = swapFun :=
    Functor.hext
      (fun x => CategoricalPullback.swap_obj Rb Bb (rightFun.obj x))
      (fun _ _ f => by
        rw [Functor.comp_map]
        exact CategoricalPullback.swap_map_heq Rb Bb (rightFun.map f))
  have hLeft : leftFun ≅ swapFun :=
    NatIso.ofComponents
      (fun x =>
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          show Bb.map (Iso.refl _).hom ≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩)).inv.app x =
            (Cat.Hom.toNatIso
                (Pseudofunctor.StrongTrans.isoApp sq.comm.symm ⟨b⟩)).hom.app x ≫
              Rb.map (Iso.refl _).hom
          rw [Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom]
          simp [Pseudofunctor.StrongTrans.isoApp_hom,
            Pseudofunctor.StrongTrans.isoApp_inv, Iso.symm_hom, Iso.refl_hom]
          exact (Category.id_comp _).trans (Category.comp_id _).symm))
      (by
        intro x y f
        apply CategoricalPullback.hom_ext
        · rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
          dsimp only [CategoricalPullback.mkIso, swapFun]
          rw [Iso.refl_hom, Iso.refl_hom]
          erw [Category.comp_id, Category.id_comp]
          erw [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst,
            CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd]
        · rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
          dsimp only [CategoricalPullback.mkIso, swapFun]
          rw [Iso.refl_hom, Iso.refl_hom]
          erw [Category.comp_id, Category.id_comp]
          erw [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd,
            CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst])
  exact Functor.isEquivalence_of_iso
    (hLeft ≪≫ eqToIso hfun.symm).symm

end HodgeAtoms.Stack
