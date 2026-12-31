module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-! # The naturality cell of `h_g` followed by a morphism out of `h_U`

For a category `C`, a morphism `g : V ⟶ U` induces the strong transformation
`h_g : h_V ⟶ h_U` of discrete pseudofunctors (TauCeti's `Pseudofunctor.ofPresheafMap` of the
natural transformation `yoneda.map g`). For a strong transformation `u : h_U ⟶ Y`, the naturality
cell of the composite `h_g ≫ u` at `k : B ⟶ B'` on an object `z : B ⟶ V` is the image under `u`
of the identification `(k ≫ z) ≫ g = k ≫ (z ≫ g)` followed by the naturality cell of `u` at
`z ≫ g`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v u

attribute [local instance] CategoryTheory.uliftCategory

/-- The naturality component of the composite of `h_g : h_V ⟶ h_U` (induced by `g : V ⟶ U`)
with a strong transformation `u : h_U ⟶ Y` is the image under `u` of the associativity arrow
followed by the naturality component of `u`. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_component"]
theorem schemeComposite_naturality_component {C : Type u} [Category.{v} C]
    (Y : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, v + 1}) (U V : C)
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj U)).StrongTrans Y)
    (g : V ⟶ U) {B B' : Cᵒᵖ} (k : B ⟶ B') (z : B.unop ⟶ V) :
    (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map g) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj V)).StrongTrans
            (CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj U))).vcomp u).naturality
        k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk z)) =
      (u.app ⟨B'⟩).toFunctor.map
        (⟨by simp only [Category.assoc]⟩ :
          (ULift.up (Discrete.mk ((k.unop ≫ z) ≫ g))) ⟶ (ULift.up (Discrete.mk (k.unop ≫ (z ≫ g))))) ≫
        (u.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (z ≫ g))) := by
  refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app
    (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map g)) u k.toLoc _).trans ?_
  congr 2

end HodgeAtoms.Stack
