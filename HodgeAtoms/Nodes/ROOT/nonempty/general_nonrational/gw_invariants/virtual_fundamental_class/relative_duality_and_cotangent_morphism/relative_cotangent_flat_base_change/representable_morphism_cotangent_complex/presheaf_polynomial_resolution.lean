module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Augmented

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

namespace PresheafPolynomial

variable {C : Type v} [Category.{w} C] (A : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Polynomial presheaf on a presheaf of variables, with coefficients in `A`. -/
def polynomial (E : Cᵒᵖ ⥤ Type u) : Cᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (MvPolynomial (E.obj U) (A.obj U))
  map f := CommRingCat.ofHom
    ((MvPolynomial.map (A.map f).hom).comp (MvPolynomial.rename (E.map f)).toRingHom)
  map_id U := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro x
      simp
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro x
      simp

/-- The polynomial presheaf as an algebra over `A`. -/
abbrev freeObj (E : Cᵒᵖ ⥤ Type u) : Under A :=
  Under.mk (Y := polynomial A E) {
    app U := CommRingCat.ofHom (MvPolynomial.C : A.obj U →+* MvPolynomial (E.obj U) (A.obj U))
    naturality U V f := by
      ext a
      change MvPolynomial.C ((A.map f).hom a) =
        MvPolynomial.map (A.map f).hom (MvPolynomial.rename (E.map f) (MvPolynomial.C a))
      rw [MvPolynomial.rename_C, MvPolynomial.map_C]
  }

def forgetFunctor : Under A ⥤ (Cᵒᵖ ⥤ Type u) :=
  Under.forget A ⋙ (Functor.whiskeringRight _ _ _).obj (forget CommRingCat.{u})

/-- Evaluation on variables is the universal property of the polynomial presheaf. -/
def homEquiv (E : Cᵒᵖ ⥤ Type u) (B : Under A) :
    (freeObj A E ⟶ B) ≃ (E ⟶ (forgetFunctor A).obj B) where
  toFun p := {
    app U := ↾(fun x => p.right.app U (MvPolynomial.X x))
    naturality U V f := by
      ext x
      have h := congrArg (fun k : (polynomial A E).obj U ⟶ B.right.obj V =>
        k (MvPolynomial.X x)) (p.right.naturality f)
      change p.right.app V (MvPolynomial.X (E.map f x)) = B.right.map f (p.right.app U (MvPolynomial.X x))
      change p.right.app V (MvPolynomial.map (A.map f).hom
        (MvPolynomial.rename (E.map f) (MvPolynomial.X x))) =
        B.right.map f (p.right.app U (MvPolynomial.X x)) at h
      simpa only [MvPolynomial.rename_X, MvPolynomial.map_X] using h
  }
  invFun p := Under.homMk (U := freeObj A E) (V := B) {
    app U := CommRingCat.ofHom (MvPolynomial.eval₂Hom (B.hom.app U).hom (p.app U))
    naturality U V f := by
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        have h := congrArg (fun k : A.obj U ⟶ B.right.obj V => k a) (B.hom.naturality f)
        change B.hom.app V (A.map f a) = B.right.map f (B.hom.app U a) at h
        change MvPolynomial.eval₂Hom (B.hom.app V).hom (p.app V)
          (MvPolynomial.map (A.map f).hom (MvPolynomial.rename (E.map f) (MvPolynomial.C a))) =
          B.right.map f (MvPolynomial.eval₂Hom (B.hom.app U).hom (p.app U) (MvPolynomial.C a))
        rw [MvPolynomial.rename_C, MvPolynomial.map_C,
          MvPolynomial.eval₂Hom_C (B.hom.app V).hom (p.app V),
          MvPolynomial.eval₂Hom_C (B.hom.app U).hom (p.app U)]
        exact h
      · intro x
        have h := congrArg (fun k : E.obj U ⟶ ((forgetFunctor A).obj B).obj V => k x)
          (p.naturality f)
        change p.app V (E.map f x) = B.right.map f (p.app U x) at h
        change MvPolynomial.eval₂Hom (B.hom.app V).hom (p.app V)
          (MvPolynomial.map (A.map f).hom (MvPolynomial.rename (E.map f) (MvPolynomial.X x))) =
          B.right.map f (MvPolynomial.eval₂Hom (B.hom.app U).hom (p.app U) (MvPolynomial.X x))
        rw [MvPolynomial.rename_X, MvPolynomial.map_X,
          MvPolynomial.eval₂Hom_X' (B.hom.app V).hom (p.app V),
          MvPolynomial.eval₂Hom_X' (B.hom.app U).hom (p.app U)]
        exact h
  } (by
    ext U a
    exact MvPolynomial.eval₂Hom_C _ _ a)
  left_inv p := by
    ext1
    apply NatTrans.ext
    funext U
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      have h := congrArg (fun k : A ⟶ B.right => k.app U a) (Under.w p)
      change (p.right.app U) (MvPolynomial.C a) = B.hom.app U a at h
      change MvPolynomial.eval₂Hom (B.hom.app U).hom (fun x => p.right.app U (MvPolynomial.X x))
          (MvPolynomial.C a) = p.right.app U (MvPolynomial.C a)
      simpa only [MvPolynomial.eval₂Hom_C] using h.symm
    · intro x
      exact MvPolynomial.eval₂Hom_X' _ _ x
  right_inv p := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    change MvPolynomial.eval₂Hom (B.hom.app U).hom (p.app U) (MvPolynomial.X x) = p.app U x
    exact MvPolynomial.eval₂Hom_X' _ _ x

theorem homEquiv_natural (E : Cᵒᵖ ⥤ Type u) (B B' : Under A)
    (k : B ⟶ B') (p : freeObj A E ⟶ B) :
    homEquiv A E B' (p ≫ k) = homEquiv A E B p ≫ (forgetFunctor A).map k := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- For presheaves of algebras under `A`, take the augmented simplicial resolution
of the free-polynomial/forgetful adjunction, with polynomial algebras formed pointwise. -/
@[blueprint "presheaf_polynomial_resolution"]
def resolution : Under A ⥤ SimplicialObject.Augmented (Under A) :=
  (Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)).toComonad.augmentedSimplicialResolution

end PresheafPolynomial

end HodgeAtoms.Stack
