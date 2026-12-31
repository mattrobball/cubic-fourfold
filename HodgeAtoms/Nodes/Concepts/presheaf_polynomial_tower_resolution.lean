module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack.PresheafPolynomial

universe u v w

/-- The free resolution of a two-stage algebra under A. In each degree the
second resolved algebra is polynomial over the first resolved algebra. -/
@[blueprint "presheaf_polynomial_tower_resolution"]
def towerResolution {C : Type v} [Category.{w} C] (A : Cᵒᵖ ⥤ CommRingCat.{u}) :
    Arrow (Under A) ⥤ SimplicialObject.Augmented (Arrow (Under A)) := by
  let V := Cᵒᵖ ⥤ Type u
  let free (E : V × V) : Arrow (Under A) :=
    let P := freeObj A E.1
    let Q := freeObj P.right E.2
    Arrow.mk (Under.homMk (U := P) (V := Under.mk (P.hom ≫ Q.hom)) Q.hom rfl)
  let forget : Arrow (Under A) ⥤ V × V :=
    (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let toGen (E : V × V) (B : Arrow (Under A)) (f : free E ⟶ B) : E ⟶ forget.obj B :=
    let P := freeObj A E.1
    let T : Under P.right := Under.mk (f.left.right ≫ B.hom.right)
    let f₂ : freeObj P.right E.2 ⟶ T := Under.homMk f.right.right
      (congrArg (fun x : (free E).left ⟶ B.right => x.right) f.w).symm
    (homEquiv A E.1 B.left f.left, homEquiv P.right E.2 T f₂)
  let ofGen (E : V × V) (B : Arrow (Under A)) (p : E ⟶ forget.obj B) : free E ⟶ B := by
    let P := freeObj A E.1
    let f₁ := (homEquiv A E.1 B.left).symm p.1
    let T : Under P.right := Under.mk (f₁.right ≫ B.hom.right)
    let f₂ := (homEquiv P.right E.2 T).symm p.2
    have hf : (free E).right.hom ≫ f₂.right = B.right.hom := by
      change (P.hom ≫ (freeObj P.right E.2).hom) ≫ f₂.right = B.right.hom
      rw [Category.assoc, Under.w f₂]
      change P.hom ≫ f₁.right ≫ B.hom.right = B.right.hom
      rw [← Category.assoc, Under.w f₁, Under.w B.hom]
    exact Arrow.homMk f₁ (Under.homMk f₂.right hf) (by
      ext1
      exact (Under.w f₂).symm)
  let e (E : V × V) (B : Arrow (Under A)) : (free E ⟶ B) ≃ (E ⟶ forget.obj B) := {
    toFun := toGen E B
    invFun := ofGen E B
    left_inv := by
      intro f
      apply Arrow.hom_ext
      · exact (homEquiv A E.1 B.left).symm_apply_apply f.left
      · ext1
        let P := freeObj A E.1
        let T (l : P ⟶ B.left) : Under P.right := Under.mk (l.right ≫ B.hom.right)
        let liftRight (l : P ⟶ B.left) (p : E.2 ⟶ (forgetFunctor A).obj B.right) :=
          ((homEquiv P.right E.2 (T l)).symm p).right
        let r : freeObj P.right E.2 ⟶ T f.left := Under.homMk f.right.right
          (congrArg (fun x : (free E).left ⟶ B.right => x.right) f.w).symm
        change liftRight ((homEquiv A E.1 B.left).symm ((homEquiv A E.1 B.left) f.left))
          ((homEquiv P.right E.2 (T f.left)) r) = f.right.right
        rw [Equiv.symm_apply_apply]
        simp only [liftRight, Equiv.symm_apply_apply]
        rfl
    right_inv := by
      intro p
      apply Prod.ext
      · exact (homEquiv A E.1 B.left).apply_symm_apply p.1
      · let P := freeObj A E.1
        let f₁ := (homEquiv A E.1 B.left).symm p.1
        let T : Under P.right := Under.mk (f₁.right ≫ B.hom.right)
        exact (homEquiv P.right E.2 T).apply_symm_apply p.2 }
  have natural (E : V × V) (B B' : Arrow (Under A)) (k : B ⟶ B') (f : free E ⟶ B) :
      e E B' (f ≫ k) = e E B f ≫ forget.map k := by
    apply Prod.ext
    · exact homEquiv_natural A E.1 B.left B'.left k.left f.left
    · apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro x
      rfl
  exact (Adjunction.adjunctionOfEquivLeft e natural).toComonad.augmentedSimplicialResolution

end HodgeAtoms.Stack.PresheafPolynomial
