module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

public section

open CategoryTheory CategoryTheory.Limits TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pasting a chart comparison with the Cartesian cell and inverting commutes with
restriction, even when the input comparison is given only up to isomorphism. -/
theorem chart_point_of_lift_naturality
    {C : Type (u+1)} [Category.{u} C]
    {P Z S B U : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u+1}}
    (z : Z ⟶ B) (e : S ⟶ B) (q : P ⟶ Z) (v : U ⟶ Z)
    (L : P ⟶ twoFiberProduct.{u+1,u} z e) (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
    {X Y : Cᵒᵖ} [IsDiscrete (S.obj ⟨X⟩)] [IsDiscrete (U.obj ⟨X⟩)]
    [IsDiscrete (S.obj ⟨Y⟩)] [IsDiscrete (U.obj ⟨Y⟩)]
    (f : X ⟶ Y) (x : twoFiberProduct.Fiber.{u+1,u} q v X)
    (y : twoFiberProduct.Fiber.{u+1,u} q v Y)
    (h : y ⟶ (twoFiberProduct.map.{u+1,u} q v f).obj x) :
    let point (A : Cᵒᵖ) (a : twoFiberProduct.Fiber.{u+1,u} q v A) :
        twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A :=
      let l := (L.app ⟨A⟩).toFunctor.obj a.fst
      let t := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨A⟩)
      ⟨l.snd, a.snd, ((z.app ⟨A⟩).toFunctor.mapIso
        (a.iso.symm ≪≫ t.app a.fst) ≪≫ l.iso).symm⟩
    point Y y = (twoFiberProduct.map.{u+1,u} e (v ≫ z) f).obj (point X x) := by
  intro point
  let m := twoFiberProduct.mapRight.{u+1,u} v L θ
  let p := twoFiberProduct.pullbackRightPullbackFst.{u+1,u} z e v
  let s := twoFiberProduct.swap.{u+1,u} (v ≫ z) e
  let F := twoFiberProduct.swap.{u+1,u} q v ≫ m ≫ p ≫ s
  have hp (A : Cᵒᵖ) [IsDiscrete (S.obj ⟨A⟩)] [IsDiscrete (U.obj ⟨A⟩)]
      (a : twoFiberProduct.Fiber.{u+1,u} q v A) :
      point A a = (F.app ⟨A⟩).toFunctor.obj a := by
    let b := ((twoFiberProduct.swap.{u+1,u} q v).app ⟨A⟩).toFunctor.obj a
    let I := twoFiberProduct.mapRightAppIso.{u+1,u} v L θ ⟨A⟩
    let i := I.app b
    let j := (twoFiberProduct.pullbackRightPullbackFstAppIso.{u+1,u} z e v ⟨A⟩).app
      ((CategoricalPullback.mapRight (v.app ⟨A⟩).toFunctor (L.app ⟨A⟩).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨A⟩))).obj b)
    let k := j.hom ≫ (p.app ⟨A⟩).toFunctor.map i.hom
    refine Eq.trans ?_ (IsDiscrete.eq_of_hom ((s.app ⟨A⟩).toFunctor.map k))
    dsimp only [s, b]
    simp only [twoFiberProduct.swap_app_toFunctor, CategoricalPullback.swap_obj,
      CategoricalPullback.mapRight_obj]
    exact (CategoricalPullback.swap_obj
      ((v.app ⟨A⟩).toFunctor ⋙ (z.app ⟨A⟩).toFunctor) (e.app ⟨A⟩).toFunctor
      ((CategoricalPullback.pullbackRightPullbackFstEquiv (z.app ⟨A⟩).toFunctor
        (e.app ⟨A⟩).toFunctor (v.app ⟨A⟩).toFunctor).functor.obj
        ⟨a.snd, (L.app ⟨A⟩).toFunctor.obj a.fst,
          a.iso.symm ≪≫ (Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp θ ⟨A⟩)).app a.fst⟩)).symm
  rw [hp Y y, hp X x]
  exact IsDiscrete.eq_of_hom ((F.app ⟨Y⟩).toFunctor.map h ≫
    (Cat.Hom.toNatIso (F.naturality f.toLoc)).hom.app x)

end HodgeAtoms.Stack
