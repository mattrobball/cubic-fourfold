module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Descent.CoGrothendieckIsStack
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe v₁ u₁ v u w

attribute [local instance] CategoryTheory.uliftCategory

/-- The strict pseudofunctor on `Cat` sending a category `C` (objects in `Type u`,
morphisms in `Type v`) to `ULiftHom.{v₁} (ULift.{u₁} C)` (objects in `Type (max u₁ u)`,
morphisms in `Type (max v₁ v)`), a functor `F` to its conjugate by the canonical
equivalences `ULiftHomULiftCategory.equiv`, and a natural transformation to its whiskering.
Its unit and composition constraints are identities. -/
private def catLift : Pseudofunctor Cat.{v, u} Cat.{max v₁ v, max u₁ u} :=
  (StrictPseudofunctor.mk'' (
    { obj C := Cat.of (ULiftHom.{v₁} (ULift.{u₁} C))
      map F := ((ULiftHom.down ⋙ ULift.downFunctor) ⋙ F.toFunctor ⋙
        (ULift.upFunctor ⋙ ULiftHom.up)).toCatHom
      map₂ η := NatTrans.toCatHom₂
        (Functor.whiskerLeft (ULiftHom.down ⋙ ULift.downFunctor)
          (Functor.whiskerRight η.toNatTrans (ULift.upFunctor ⋙ ULiftHom.up)))
      map₂_whisker_left := by
        intros
        ext
        simp
        exact (Category.id_comp _).symm
      map₂_whisker_right := by
        intros
        ext
        simp
        exact (Category.id_comp _).symm } :
      StrictPseudofunctorPreCore Cat.{v, u} Cat.{max v₁ v, max u₁ u})).toPseudofunctor

/-- The component of a whiskered natural transformation under `catLift` is the image
under the canonical equivalence of its component at the underlying object. -/
private theorem catLift_map₂_app {C D : Cat.{v, u}} {φ ψ : C ⟶ D} (η : φ ⟶ ψ)
    (X : catLift.obj C) :
    (catLift.map₂ η).toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} D).functor.map
        (η.toNatTrans.app ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} C).inverse.obj X)) := rfl

/-- The forward component of a whiskered isomorphism under `catLift`. -/
private theorem catLift_map₂Iso_hom_app {C D : Cat.{v, u}} {F G : C ⟶ D} (α : F ≅ G)
    (X : catLift.obj C) :
    (catLift.map₂Iso α).hom.toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} D).functor.map
        (α.hom.toNatTrans.app ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} C).inverse.obj X)) := rfl

/-- The inverse component of a whiskered isomorphism under `catLift`. -/
private theorem catLift_map₂Iso_inv_app {C D : Cat.{v, u}} {F G : C ⟶ D} (α : F ≅ G)
    (X : catLift.obj C) :
    (catLift.map₂Iso α).inv.toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} D).functor.map
        (α.inv.toNatTrans.app ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} C).inverse.obj X)) := rfl

/-- The composition constraint of the strict lift `catLift` has identity components. -/
private theorem catLift_mapComp_hom_app {C D E : Cat.{v, u}} (φ : C ⟶ D) (γ : D ⟶ E)
    (X : catLift.obj C) :
    (catLift.mapComp φ γ).hom.toNatTrans.app X = 𝟙 _ := rfl

/-- The inverse composition constraint of the strict lift `catLift` has identity
components. -/
private theorem catLift_mapComp_inv_app {C D E : Cat.{v, u}} (φ : C ⟶ D) (γ : D ⟶ E)
    (X : catLift.obj C) :
    (catLift.mapComp φ γ).inv.toNatTrans.app X = 𝟙 _ := rfl

/-- The unit constraint of the strict lift `catLift` has identity components. -/
private theorem catLift_mapId_hom_app (C : Cat.{v, u}) (X : catLift.obj C) :
    (catLift.mapId C).hom.toNatTrans.app X = 𝟙 _ := rfl

/-- The forward component of a whiskered isomorphism for a pseudofunctor composed
with `catLift` is the image under the canonical equivalence. -/
private theorem comp_catLift_map₂Iso_hom_app {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    {a b : LocallyDiscrete 𝒮ᵒᵖ} {φ ψ : a ⟶ b} (α : φ ≅ ψ) (X : (F.comp catLift).obj a) :
    ((F.comp catLift).map₂Iso α).hom.toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj b)).functor.map
        ((F.map₂Iso α).hom.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) := rfl

/-- The inverse component of a whiskered isomorphism for a pseudofunctor composed
with `catLift` is the image under the canonical equivalence. -/
private theorem comp_catLift_map₂Iso_inv_app {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    {a b : LocallyDiscrete 𝒮ᵒᵖ} {φ ψ : a ⟶ b} (α : φ ≅ ψ) (X : (F.comp catLift).obj a) :
    ((F.comp catLift).map₂Iso α).inv.toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj b)).functor.map
        ((F.map₂Iso α).inv.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward `mapComp'` component of a pseudofunctor composed with `catLift` is the
image under the canonical equivalence of the corresponding component. -/
private theorem comp_catLift_mapComp'_hom_app {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    {a b c : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b) (γ : b ⟶ c) (φγ : a ⟶ c) (h : φ ≫ γ = φγ)
    (X : (F.comp catLift).obj a) :
    ((F.comp catLift).mapComp' φ γ φγ h).hom.toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).functor.map
        ((F.mapComp' φ γ φγ h).hom.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) := by
  show ((F.comp catLift).map₂Iso (eqToIso (by rw [h]))).hom.toNatTrans.app X ≫
      (catLift.map₂Iso (F.mapComp φ γ)).hom.toNatTrans.app X ≫
        (catLift.mapComp (F.map φ) (F.map γ)).hom.toNatTrans.app X =
    (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).functor.map
      ((F.map₂Iso (eqToIso (by rw [h]))).hom.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X) ≫
        (F.mapComp φ γ).hom.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X))
  rw [comp_catLift_map₂Iso_hom_app, catLift_map₂Iso_hom_app,
    catLift_mapComp_hom_app, Category.comp_id, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse `mapComp'` component of a pseudofunctor composed with `catLift` is the
image under the canonical equivalence of the corresponding component. -/
private theorem comp_catLift_mapComp'_inv_app {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    {a b c : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b) (γ : b ⟶ c) (φγ : a ⟶ c) (h : φ ≫ γ = φγ)
    (X : (F.comp catLift).obj a) :
    ((F.comp catLift).mapComp' φ γ φγ h).inv.toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).functor.map
        ((F.mapComp' φ γ φγ h).inv.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) := by
  have key : ((F.comp catLift).mapComp' φ γ φγ h).inv.toNatTrans.app X ≫
        ((F.comp catLift).mapComp' φ γ φγ h).hom.toNatTrans.app X = 𝟙 _ :=
    Cat.Hom.inv_hom_id_toNatTrans_app _ _
  rw [comp_catLift_mapComp'_hom_app] at key
  have key2 : (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).functor.map
        ((F.mapComp' φ γ φγ h).inv.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) ≫
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).functor.map
        ((F.mapComp' φ γ φγ h).hom.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) = 𝟙 _ := by
    rw [← Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app]
    exact (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).functor.map_id _
  exact (cancel_mono _).mp (key.trans key2.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The unit component of a pseudofunctor composed with `catLift` is the image under
the canonical equivalence of the corresponding component. -/
private theorem comp_catLift_mapId_hom_app {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    (a : LocallyDiscrete 𝒮ᵒᵖ) (X : (F.comp catLift).obj a) :
    ((F.comp catLift).mapId a).hom.toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map
        ((F.mapId a).hom.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) := by
  show (catLift.map₂Iso (F.mapId a)).hom.toNatTrans.app X ≫
      (catLift.mapId (F.obj a)).hom.toNatTrans.app X =
    (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map
      ((F.mapId a).hom.toNatTrans.app
        ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X))
  rw [catLift_map₂Iso_hom_app, catLift_mapId_hom_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of descent data along the universe lift `catLift`, upward: postcompose
componentwise with the canonical equivalences. -/
private def catLiftDescentFunctorUp {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    {ι : Type w} {S : 𝒮} {X : ι → 𝒮} (f : ∀ i, X i ⟶ S) :
    F.DescentData f ⥤ (F.comp catLift).DescentData f where
  obj D :=
    { obj i := (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
        (F.obj (.mk (op (X i))))).functor.obj (D.obj i)
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
          (D.hom q f₁ f₂ hf₁ hf₂)
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        have hmap : ∀ {a b : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b)
            {U V : (F.comp catLift).obj a} (ψ : U ⟶ V),
            ((F.comp catLift).map φ).toFunctor.map ψ =
              (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj b)).functor.map
                ((F.map φ).toFunctor.map
                  ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map ψ)) :=
          fun {a b} φ {U V} ψ => rfl
        have hcancelM : ∀ (a : LocallyDiscrete 𝒮ᵒᵖ) {U V : F.obj a} (ψ : U ⟶ V),
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map ψ) = ψ :=
          fun a {U V} ψ => rfl
        have hcancelO : ∀ (a : LocallyDiscrete 𝒮ᵒᵖ) (U : F.obj a),
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.obj U) = U :=
          fun a U => rfl
        rw [← D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂,
          Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp]
        have h1 := Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp
          (F := F.comp catLift.{v₁, u₁, v, u})
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
            (D.hom q f₁ f₂ hf₁ hf₂)) g gf₁ gf₂ hgf₁ hgf₂
        refine h1.trans ?_
        show ((F.comp catLift.{v₁, u₁, v, u}).mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
              (by aesop)).hom.toNatTrans.app
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
              (F.obj (.mk (op (X i₁))))).functor.obj (D.obj i₁)) ≫
          ((F.comp catLift).map g.op.toLoc).toFunctor.map
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
              (D.hom q f₁ f₂ hf₁ hf₂)) ≫
          ((F.comp catLift.{v₁, u₁, v, u}).mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
              (by aesop)).inv.toNatTrans.app
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
              (F.obj (.mk (op (X i₂))))).functor.obj (D.obj i₂)) =
        (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y')))).functor.map
          ((F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
              (by aesop)).hom.toNatTrans.app (D.obj i₁) ≫
            (F.map g.op.toLoc).toFunctor.map (D.hom q f₁ f₂ hf₁ hf₂) ≫
            (F.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
              (by aesop)).inv.toNatTrans.app (D.obj i₂))
        rw [comp_catLift_mapComp'_hom_app F f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by aesop)
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
              (F.obj (.mk (op (X i₁))))).functor.obj (D.obj i₁)),
          comp_catLift_mapComp'_inv_app F f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (by aesop)
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
              (F.obj (.mk (op (X i₂))))).functor.obj (D.obj i₂)),
          hmap g.op.toLoc
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
              (D.hom q f₁ f₂ hf₁ hf₂)),
          hcancelM, Functor.map_comp, Functor.map_comp]
        try rfl
      hom_self Y q i g hg := by
        show (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
            (D.hom q g g hg) = 𝟙 _
        rw [D.hom_self q g hg]
        exact (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
          (F.obj (.mk (op Y)))).functor.map_id _
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
        show (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
              (D.hom q f₁ f₂ hf₁ hf₂) ≫
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
              (D.hom q f₂ f₃ hf₂ hf₃) =
          (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
            (D.hom q f₁ f₃ hf₁ hf₃)
        rw [← Functor.map_comp, D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
  map φ :=
    { hom i := (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
        (F.obj (.mk (op (X i))))).functor.map (φ.hom i)
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        have hmap : ∀ {a b : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b)
            {U V : (F.comp catLift).obj a} (ψ : U ⟶ V),
            ((F.comp catLift).map φ).toFunctor.map ψ =
              (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj b)).functor.map
                ((F.map φ).toFunctor.map
                  ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map ψ)) :=
          fun {a b} φ {U V} ψ => rfl
        have hcancelM : ∀ (a : LocallyDiscrete 𝒮ᵒᵖ) {U V : F.obj a} (ψ : U ⟶ V),
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map ψ) = ψ :=
          fun a {U V} ψ => rfl
        rw [hmap, hmap, hcancelM, hcancelM]
        dsimp only
        rw [← Functor.map_comp, ← Functor.map_comp, φ.comm q f₁ f₂ hf₁ hf₂] }
  map_id D := by ext i; rfl
  map_comp φ ψ := by ext i; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport of descent data along the universe lift `catLift`, downward:
postcompose componentwise with the inverse canonical equivalences. -/
private def catLiftDescentFunctorDown {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    {ι : Type w} {S : 𝒮} {X : ι → 𝒮} (f : ∀ i, X i ⟶ S) :
    (F.comp catLift).DescentData f ⥤ F.DescentData f where
  obj D :=
    { obj i := (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
        (F.obj (.mk (op (X i))))).inverse.obj (D.obj i)
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).inverse.map
          (D.hom q f₁ f₂ hf₁ hf₂)
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        have hmap' : ∀ {a b : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b)
            {U V : F.obj a} (ψ : U ⟶ V),
            (F.map φ).toFunctor.map ψ =
              (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj b)).inverse.map
                (((F.comp catLift).map φ).toFunctor.map
                  ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map ψ)) :=
          fun {a b} φ {U V} ψ => rfl
        have hcancelM' : ∀ (a : LocallyDiscrete 𝒮ᵒᵖ) {U V : (F.comp catLift).obj a}
            (ψ : U ⟶ V),
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map ψ) = ψ :=
          fun a {U V} ψ => rfl
        have hcancelM : ∀ (a : LocallyDiscrete 𝒮ᵒᵖ) {U V : F.obj a} (ψ : U ⟶ V),
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map ψ) = ψ :=
          fun a {U V} ψ => rfl
        rw [← D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂,
          Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp, Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp]
        show (F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by aesop)).hom.toNatTrans.app
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
                (F.obj (.mk (op (X i₁))))).inverse.obj (D.obj i₁)) ≫
            (F.map g.op.toLoc).toFunctor.map
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).inverse.map
                (D.hom q f₁ f₂ hf₁ hf₂)) ≫
            (F.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (by aesop)).inv.toNatTrans.app
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
                (F.obj (.mk (op (X i₂))))).inverse.obj (D.obj i₂)) =
          (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y')))).inverse.map
            (((F.comp catLift).mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
                (by aesop)).hom.toNatTrans.app (D.obj i₁) ≫
              ((F.comp catLift).map g.op.toLoc).toFunctor.map (D.hom q f₁ f₂ hf₁ hf₂) ≫
              ((F.comp catLift).mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
                (by aesop)).inv.toNatTrans.app (D.obj i₂))
        have keyH := congrArg
          (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y')))).inverse.map
          (comp_catLift_mapComp'_hom_app F f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by aesop)
            (D.obj i₁))
        have keyI := congrArg
          (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y')))).inverse.map
          (comp_catLift_mapComp'_inv_app F f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (by aesop)
            (D.obj i₂))
        simp only [hcancelM] at keyH keyI
        rw [← keyH, ← keyI, hmap', hcancelM', Functor.map_comp, Functor.map_comp]
      hom_self Y q i g hg := by
        show (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).inverse.map
            (D.hom q g g hg) = 𝟙 _
        rw [D.hom_self q g hg]
        exact (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
          (F.obj (.mk (op Y)))).inverse.map_id _
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
        show (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).inverse.map
              (D.hom q f₁ f₂ hf₁ hf₂) ≫
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).inverse.map
              (D.hom q f₂ f₃ hf₂ hf₃) =
          (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).inverse.map
            (D.hom q f₁ f₃ hf₁ hf₃)
        rw [← Functor.map_comp, D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
  map φ :=
    { hom i := (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
        (F.obj (.mk (op (X i))))).inverse.map (φ.hom i)
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        have hmap' : ∀ {a b : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b)
            {U V : F.obj a} (ψ : U ⟶ V),
            (F.map φ).toFunctor.map ψ =
              (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj b)).inverse.map
                (((F.comp catLift).map φ).toFunctor.map
                  ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map ψ)) :=
          fun {a b} φ {U V} ψ => rfl
        have hcancelM' : ∀ (a : LocallyDiscrete 𝒮ᵒᵖ) {U V : (F.comp catLift).obj a}
            (ψ : U ⟶ V),
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map ψ) = ψ :=
          fun a {U V} ψ => rfl
        rw [hmap', hmap', hcancelM', hcancelM']
        dsimp only
        rw [← Functor.map_comp, ← Functor.map_comp, φ.comm q f₁ f₂ hf₁ hf₂] }
  map_id D := by ext i; rfl
  map_comp φ ψ := by ext i; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Being a stack for a presieve is unchanged by composing with the universe lift
`catLift`: descent data are transported componentwise along the canonical
equivalences, and the `toDescentData` functors agree up to isomorphism. -/
private theorem isStackFor_comp_catLift {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u}) {S : 𝒮} (R : Presieve S) :
    (F.comp catLift.{v₁, u₁, v, u}).IsStackFor R ↔ F.IsStackFor R := by
  rw [Pseudofunctor.isStackFor_iff, Pseudofunctor.isStackFor_iff]
  have hff : (catLiftDescentFunctorUp F (fun g : R.category => g.obj.hom)).Faithful :=
    { map_injective := by
        intro D₁ D₂ φ φ' h
        ext i
        have hi := congrArg (fun ψ => ψ.hom i) h
        exact (inferInstance : (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
          (F.obj (.mk (op i.obj.left)))).functor.Faithful).map_injective hi }
  have hfull : (catLiftDescentFunctorUp F (fun g : R.category => g.obj.hom)).Full :=
    { map_surjective := by
        intro D₁ D₂ ψ
        refine ⟨⟨fun i => (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u}
            (F.obj (.mk (op i.obj.left)))).inverse.map (ψ.hom i), ?_⟩, ?_⟩
        · intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
          have hmap : ∀ {a b : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b)
              {U V : (F.comp catLift).obj a} (ψ : U ⟶ V),
              ((F.comp catLift).map φ).toFunctor.map ψ =
                (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj b)).functor.map
                  ((F.map φ).toFunctor.map
                    ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map ψ)) :=
            fun {a b} φ {U V} ψ => rfl
          have hcancelM : ∀ (a : LocallyDiscrete 𝒮ᵒᵖ) {U V : F.obj a} (ψ : U ⟶ V),
              (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map
                ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).functor.map ψ) = ψ :=
            fun a {U V} ψ => rfl
          have key := congrArg
            (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).inverse.map
            (ψ.comm q f₁ f₂ hf₁ hf₂)
          simp only [Functor.map_comp, hmap, hcancelM] at key
          exact key
        · ext i
          simp only [catLiftDescentFunctorUp]
          rfl }
  have hessj : (catLiftDescentFunctorUp F (fun g : R.category => g.obj.hom)).EssSurj :=
    { mem_essImage := fun E' => ⟨(catLiftDescentFunctorDown F _).obj E',
      ⟨Pseudofunctor.DescentData.isoMk (fun i => Iso.refl _) (by
        intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
        show ((F.comp catLift).map f₁.op.toLoc).toFunctor.map (𝟙 (E'.obj i₁)) ≫
            E'.hom q f₁ f₂ hf₁ hf₂ =
          (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).inverse.map
              (E'.hom q f₁ f₂ hf₁ hf₂)) ≫
            ((F.comp catLift).map f₂.op.toLoc).toFunctor.map (𝟙 (E'.obj i₂))
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
        exact (Category.comp_id _).symm)⟩⟩ }
  haveI hEup : (catLiftDescentFunctorUp F (fun g : R.category => g.obj.hom)).IsEquivalence := by
    haveI := hff
    haveI := hfull
    haveI := hessj
    exact {}
  have hiso : F.toDescentData (fun g : R.category => g.obj.hom) ⋙
        catLiftDescentFunctorUp F (fun g : R.category => g.obj.hom) ≅
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op S)))).functor ⋙
        (F.comp catLift.{v₁, u₁, v, u}).toDescentData (fun g : R.category => g.obj.hom) :=
    NatIso.ofComponents (fun M => Pseudofunctor.DescentData.isoMk (fun i => Iso.refl _) (by
      intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
      show ((F.comp catLift).map f₁.op.toLoc).toFunctor.map (𝟙 _) ≫
          (((F.comp catLift).mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc
              (by simp [← hf₁])).inv.toNatTrans.app
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op S)))).functor.obj M) ≫
            ((F.comp catLift).mapComp' i₂.obj.hom.op.toLoc f₂.op.toLoc q.op.toLoc
              (by simp [← hf₂])).hom.toNatTrans.app
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op S)))).functor.obj M)) =
        (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op Y)))).functor.map
          ((F.mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc
              (by simp [← hf₁])).inv.toNatTrans.app M ≫
            ((F.mapComp' i₂.obj.hom.op.toLoc f₂.op.toLoc q.op.toLoc
              (by simp [← hf₂])).hom.toNatTrans.app M)) ≫
          ((F.comp catLift).map f₂.op.toLoc).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp,
        comp_catLift_mapComp'_inv_app F i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc
          (by simp [← hf₁])
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op S)))).functor.obj M),
        comp_catLift_mapComp'_hom_app F i₂.obj.hom.op.toLoc f₂.op.toLoc q.op.toLoc
          (by simp [← hf₂])
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op S)))).functor.obj M),
        Functor.map_comp]
      try exact (Category.comp_id _).symm)) (by
      intro M N ψ
      ext i
      simp only [Pseudofunctor.DescentData.comp_hom,
        Pseudofunctor.DescentData.isoMk_hom_hom, Iso.refl_hom, Category.comp_id,
        Category.id_comp]
      try rfl)
  constructor
  · intro h
    haveI := h
    haveI : ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op S)))).functor ⋙
        (F.comp catLift.{v₁, u₁, v, u}).toDescentData
          (fun g : R.category => g.obj.hom)).IsEquivalence :=
      ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op S)))).trans
        ((F.comp catLift.{v₁, u₁, v, u}).toDescentData
          (fun g : R.category => g.obj.hom)).asEquivalence).isEquivalence_functor
    haveI : (F.toDescentData (fun g : R.category => g.obj.hom) ⋙
        catLiftDescentFunctorUp F (fun g : R.category => g.obj.hom)).IsEquivalence :=
      Functor.isEquivalence_of_iso hiso.symm
    exact Functor.isEquivalence_of_comp_right (F.toDescentData (fun g : R.category => g.obj.hom))
      (catLiftDescentFunctorUp F (fun g : R.category => g.obj.hom))
  · intro h
    haveI := h
    haveI : (F.toDescentData (fun g : R.category => g.obj.hom) ⋙
        catLiftDescentFunctorUp F (fun g : R.category => g.obj.hom)).IsEquivalence :=
      inferInstance
    haveI := Functor.isEquivalence_of_iso hiso
    exact Functor.isEquivalence_of_comp_left
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj (.mk (op S)))).functor
      ((F.comp catLift.{v₁, u₁, v, u}).toDescentData (fun g : R.category => g.obj.hom))

set_option backward.isDefEq.respectTransparency false in
/-- The composition component of a pseudofunctor composed with `catLift` is the image
under the canonical equivalence of the corresponding component. -/
private theorem comp_catLift_mapComp_hom_app {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    {a b c : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b) (γ : b ⟶ c) (X : (F.comp catLift).obj a) :
    ((F.comp catLift).mapComp φ γ).hom.toNatTrans.app X =
      (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).functor.map
        ((F.mapComp φ γ).hom.toNatTrans.app
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) := by
  show (catLift.map₂Iso (F.mapComp φ γ)).hom.toNatTrans.app X ≫
      (catLift.mapComp (F.map φ) (F.map γ)).hom.toNatTrans.app X =
    (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).functor.map
      ((F.mapComp φ γ).hom.toNatTrans.app
        ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X))
  rw [catLift_map₂Iso_hom_app, catLift_mapComp_hom_app, Category.comp_id]

attribute [local implicit_reducible] CategoryTheory.Functor.Fiber
  CategoryTheory.Functor.Fiber.mk CategoryTheory.Functor.Fiber.fiberInclusion
  Stacks.CategoryTheory.Functor.IsFibered.fiberPullback
  Stacks.CategoryTheory.Functor.IsFibered.pbObj Stacks.CategoryTheory.Functor.IsFibered.pbMap

set_option backward.isDefEq.respectTransparency false in
/-- The unity coherence of the comparison of an arbitrary-universe pseudofunctor with
the pullback pseudofunctor of its Grothendieck construction, ported from
`CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp_comp_pbMapId` in the Stacks
library (which is stated there only for pseudofunctors valued in
`Cat.{max v₁ v₂, max u₁ u₂}`; the proof is universe-independent). -/
private theorem pullbackCmp_comp_pbMapId' {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    (a : LocallyDiscrete 𝒮ᵒᵖ) (X : F.obj a) :
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp F (𝟙 a) X).hom ≫
        (Stacks.CategoryTheory.Functor.IsFibered.pbMapId (Pseudofunctor.CoGrothendieck.forget F) a).hom.toNatTrans.app
          ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj X) =
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).map
        ((F.mapId a).hom.toNatTrans.app X) := by
  have hι : ∀ (S : 𝒮) {X Y : F.obj ⟨op S⟩} (α : X ⟶ Y),
      Functor.Fiber.fiberInclusion.map
          ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F S).map α) =
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.vertHom F S α := fun S {X Y} α => rfl
  apply Functor.Fiber.fiberInclusion.map_injective
  have hfac : Functor.Fiber.fiberInclusion.map
        (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp F (𝟙 a) X).hom ≫
      Functor.IsPreFibered.pullbackMap
        ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj X).property
        (𝟙 a.as.unop) =
      Pseudofunctor.CoGrothendieck.cartesianLift X (𝟙 a.as.unop) :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp_hom_fac F (𝟙 a) X
  rw [CategoryTheory.Functor.map_comp, Stacks.CategoryTheory.Functor.IsFibered.pbMapId_hom_app,
    Stacks.CategoryTheory.Functor.IsFibered.cmpUnderlying_cartPullback_cartId, hfac, hι]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.vertHom]

set_option backward.isDefEq.respectTransparency false in
/-- The functoriality coherence of the comparison of an arbitrary-universe
pseudofunctor with the pullback pseudofunctor of its Grothendieck construction,
ported from `CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp_comp_pbMapComp`
in the Stacks library (stated there only for `Cat.{max v₁ v₂, max u₁ u₂}`; the proof
is universe-independent). -/
private theorem pullbackCmp_comp_pbMapComp' {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    {a b c : LocallyDiscrete 𝒮ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (X : F.obj a) :
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F (f ≫ g)).hom.app X ≫
        (Stacks.CategoryTheory.Functor.IsFibered.pbMapComp (Pseudofunctor.CoGrothendieck.forget F) f g).hom.toNatTrans.app
          ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj X) =
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F c.as.unop).map
          ((F.mapComp f g).hom.toNatTrans.app X) ≫
        (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F g).hom.app
          ((F.map f).toFunctor.obj X) ≫
          (Stacks.CategoryTheory.Functor.IsFibered.fiberPullback g.as.unop).map
            ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F f).hom.app X) := by
  have hι : ∀ (S : 𝒮) {X Y : F.obj ⟨op S⟩} (α : X ⟶ Y),
      Functor.Fiber.fiberInclusion.map
          ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F S).map α) =
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.vertHom F S α := fun S {X Y} α => rfl
  have hcmp : ∀ {a b : LocallyDiscrete 𝒮ᵒᵖ} (φ : a ⟶ b) (X : F.obj a),
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F φ).hom.app X =
        (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp F φ X).hom := fun φ X => rfl
  let _ := (Stacks.CategoryTheory.Functor.IsFibered.cartComp (p := Pseudofunctor.CoGrothendieck.forget F)
    f.as.unop g.as.unop).isCart
    ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj X)
  refine Stacks.CategoryTheory.Functor.fiber_hom_ext_of_cartesian (g.as.unop ≫ f.as.unop)
    ((Stacks.CategoryTheory.Functor.IsFibered.cartComp (p := Pseudofunctor.CoGrothendieck.forget F)
      f.as.unop g.as.unop).proj
      ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj X))
    (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _) _ _ ?_
  rw [CategoryTheory.Functor.map_comp, Category.assoc, Stacks.CategoryTheory.Functor.IsFibered.pbMapComp_hom_app,
    Stacks.CategoryTheory.Functor.IsFibered.CartStruct.cmpUnderlying_fac,
    Stacks.CategoryTheory.Functor.IsFibered.cartPullback_proj, hcmp,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp_hom_fac]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    Category.assoc, hι,
    show (Stacks.CategoryTheory.Functor.IsFibered.cartComp (p := Pseudofunctor.CoGrothendieck.forget F)
          f.as.unop g.as.unop).proj
          ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj X)
        = Functor.IsPreFibered.pullbackMap
            ((Stacks.CategoryTheory.Functor.IsFibered.fiberPullback f.as.unop).obj
              ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj X)).property
              g.as.unop ≫
          Functor.IsPreFibered.pullbackMap
            ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj X).property
            f.as.unop from rfl]
  rw [show (Stacks.CategoryTheory.Functor.IsFibered.fiberPullback g.as.unop).map
        ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F f).hom.app X)
        = Stacks.CategoryTheory.Functor.IsFibered.fiberPullbackMap g.as.unop
          ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F f).hom.app X) from rfl,
    ← Category.assoc (Functor.Fiber.fiberInclusion.map
      (Stacks.CategoryTheory.Functor.IsFibered.fiberPullbackMap g.as.unop
        ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F f).hom.app X))),
    Stacks.CategoryTheory.Functor.IsFibered.fiberPullbackMap_comm, Category.assoc, hcmp, hcmp]
  dsimp only [CategoryTheory.Functor.comp_obj]
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp_hom_fac F f X]
  refine Eq.trans
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.cartesianLift_of_comp F f.as.unop g.as.unop X
      ((F.mapComp f g).hom.toNatTrans.app X) rfl) ?_
  simp only [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp_hom_fac F g]
  exact congrArg _ (Category.assoc _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of `F.comp catLift` with the pullback pseudofunctor of the
Grothendieck construction of `F`, as a strong transformation: the component at an
object is the fibre identification of `F` conjugated by the canonical equivalence,
and the naturality constraint is the whiskered `pullbackCmpIso`. -/
private noncomputable def catLiftPullbackStrongTrans {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u}) :
    (F.comp catLift).StrongTrans
      (Stacks.CategoryTheory.Functor.IsFibered.pullbackPseudofunctor (Pseudofunctor.CoGrothendieck.forget F)) :=
  Stacks.CategoryTheory.Pseudofunctor.catStrongTransOfIsLocallyDiscrete (F.comp catLift)
    (Stacks.CategoryTheory.Functor.IsFibered.pullbackPseudofunctor (Pseudofunctor.CoGrothendieck.forget F))
    (fun a => (ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse ⋙
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop)
    (fun {a b} φ => NatIso.ofComponents
      (fun X => (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F φ).app
        ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X))
      (fun {X Y} ψ => (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F φ).hom.naturality _))
    (fun a X => by
      show (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmp F (𝟙 a)
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)).hom ≫
          (Stacks.CategoryTheory.Functor.IsFibered.pbMapId (Pseudofunctor.CoGrothendieck.forget F) a).hom.toNatTrans.app
            ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) =
        (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).map
          ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.map
            (((F.comp catLift).mapId a).hom.toNatTrans.app X))
      rw [comp_catLift_mapId_hom_app]
      exact pullbackCmp_comp_pbMapId' F a
        ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X))
    (fun {a b c} f g X => by
      show (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F (f ≫ g)).hom.app
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X) ≫
          (Stacks.CategoryTheory.Functor.IsFibered.pbMapComp (Pseudofunctor.CoGrothendieck.forget F) f g).hom.toNatTrans.app
            ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).obj
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) =
        (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F c.as.unop).map
            ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj c)).inverse.map
              (((F.comp catLift).mapComp f g).hom.toNatTrans.app X)) ≫
          (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F g).hom.app
            ((F.map f).toFunctor.obj
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X)) ≫
          (Stacks.CategoryTheory.Functor.IsFibered.fiberPullback g.as.unop).map
            ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.pullbackCmpIso F f).hom.app
              ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X))
      rw [comp_catLift_mapComp_hom_app]
      exact pullbackCmp_comp_pbMapComp' F f g
        ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse.obj X))

/-- A pseudofunctor valued in `Cat.{v, u}` (arbitrary universes) is a stack for a
Grothendieck topology exactly when the forgetful functor from its Grothendieck
construction is a stack in the sense of Stacks 026F.

This is the bridge needed to use Stacks 09WX
(`Functor.isStack_comp_of_isInheritedTopology`), which is stated for functors.
The Stacks library proves this equivalence
(`Pseudofunctor.CoGrothendieck.isStack_forget_iff`) only for pseudofunctors
valued in `Cat.{max v₁ v₂, max u₁ u₂}`; the missing step is transport of the
stack condition along the universe lifts of the fibre categories
(`catULift`/`catObjectULift`) into those universes, at the level of descent
data. -/
@[blueprint "pseudofunctor_is_stack_iff_forget"]
theorem pseudofunctor_isStack_iff_forget {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u})
    (J : GrothendieckTopology 𝒮) :
    F.IsStack J ↔ (Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget F)) J := by
  have hτ : ∀ a : LocallyDiscrete 𝒮ᵒᵖ,
      ((catLiftPullbackStrongTrans F).app a).toFunctor.IsEquivalence := by
    intro a
    haveI : (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).IsEquivalence := by
      haveI : (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).Full :=
        inferInstance
      haveI : (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).Faithful :=
        inferInstance
      haveI : (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).EssSurj :=
        inferInstance
      exact {}
    show ((ULiftHomULiftCategory.equiv.{v₁, u₁, v, u} (F.obj a)).inverse ⋙
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.fiberFunctor F a.as.unop).IsEquivalence
    infer_instance
  have hFG : (F.comp catLift).IsStack J ↔
      (Stacks.CategoryTheory.Functor.IsFibered.pullbackPseudofunctor
        (Pseudofunctor.CoGrothendieck.forget F)).IsStack J := by
    constructor
    · intro h
      exact Pseudofunctor.IsStack.of_isStackFor (fun S R hR =>
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.isStackFor_iff_of_app_isEquivalence (catLiftPullbackStrongTrans F)) hτ
          R.arrows).mp ((F.comp catLift).isStackFor' R hR))
    · intro h
      exact Pseudofunctor.IsStack.of_isStackFor (fun S R hR =>
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.isStackFor_iff_of_app_isEquivalence (catLiftPullbackStrongTrans F)) hτ
          R.arrows).mpr
          ((Stacks.CategoryTheory.Functor.IsFibered.pullbackPseudofunctor
            (Pseudofunctor.CoGrothendieck.forget F)).isStackFor' R hR))
  have hF' : (F.comp catLift).IsStack J ↔ F.IsStack J :=
    ⟨fun h => Pseudofunctor.IsStack.of_isStackFor (fun S R hR =>
      (isStackFor_comp_catLift F R.arrows).mp ((F.comp catLift).isStackFor' R hR)),
     fun h => Pseudofunctor.IsStack.of_isStackFor (fun S R hR =>
      (isStackFor_comp_catLift F R.arrows).mpr (F.isStackFor' R hR))⟩
  have hgen : (Stacks.CategoryTheory.Functor.IsFibered.pullbackPseudofunctor
        (Pseudofunctor.CoGrothendieck.forget F)).IsStack J ↔
      (Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget F)) J :=
    Stacks.CategoryTheory.Functor.isStack_pullbackPseudofunctor_iff _ J
  exact hF'.symm.trans (hFG.trans hgen)

end HodgeAtoms.Stack
