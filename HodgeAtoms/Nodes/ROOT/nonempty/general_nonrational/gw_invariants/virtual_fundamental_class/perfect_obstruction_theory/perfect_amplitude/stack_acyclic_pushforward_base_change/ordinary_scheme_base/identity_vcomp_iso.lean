module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import Mathlib.AlgebraicGeometry.Scheme

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing with the identity of a discrete pseudofunctor, or inserting an identity in the
middle of a composite, gives canonically isomorphic strong transformations. -/
theorem exists_iso_identity_vcomp {D : Scheme.{u}}
    {Y X : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
    (A : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).StrongTrans Y)
    (w : Y.StrongTrans X) :
    ∃ η : @Iso ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)) ⟶ X)
        (Pseudofunctor.StrongTrans.homCategory
          (F := Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)) (G := X))
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (𝟙 (yoneda.obj D)))
          (A.vcomp w))
        ((A.vcomp (Pseudofunctor.StrongTrans.id Y)).vcomp w),
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj D)).obj T),
        (η.hom.as.app T).toNatTrans.app x = 𝟙 (((A.vcomp w).app T).toFunctor.obj x) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _) (by
      rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ h
      obtain rfl : x = y := Discrete.eq_of_hom h
      have h1 : h = 𝟙 _ := rfl
      rw [h1]
      exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))))
    (fun {T T'} f => by
      apply Cat.Hom₂.ext
      ext x
      cases x with | up x =>
      cases x with | mk x =>
      change 𝟙 _ ≫ _ = _ ≫ (X.map f).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      have h1 : ((Pseudofunctor.ofPresheafMap (𝟙 (yoneda.obj D))).naturality f).hom.toNatTrans.app
          (ULift.up (Discrete.mk x)) = 𝟙 _ := rfl
      simp [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.id,
        HodgeAtoms.Stack.ofPresheafHom]
      erw [h1]
      repeat first
        | erw [CategoryTheory.Functor.map_id]
        | erw [Category.id_comp]
      rfl), fun T x => rfl⟩

end HodgeAtoms.Stack
