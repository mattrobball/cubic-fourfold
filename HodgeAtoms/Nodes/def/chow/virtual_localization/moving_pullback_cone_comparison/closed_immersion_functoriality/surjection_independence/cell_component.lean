module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

/-!
# Components of composite cells and of the unitors
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The component of a composite of cells is the composite of the components. -/
theorem coGrothendieckMapIso_trans_app {A B : StackInGroupoids.{u}} {f₁ f₂ f₃ : StackInGroupoids.Hom A B}
    (e₁ : @Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f₁ f₂)
    (e₂ : @Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f₂ f₃)
    (x : A.toSchPseudofunctor.CoGrothendieck) :
    (coGrothendieckMapIso (e₁ ≪≫ e₂)).hom.app x =
      (coGrothendieckMapIso e₁).hom.app x ≫ (coGrothendieckMapIso e₂).hom.app x := by
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
    Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    CategoryTheory.Cat.Hom.toNatTrans_comp]
  simp only [CategoryTheory.NatTrans.comp_app]
  rw [Functor.map_comp]

/-- The component of the cell of an equality of maps is the arrow of the equality of the images. -/
theorem coGrothendieckMapIso_eqToIso_app {F G : SchPseudofunctor.{u}} {f₁ f₂ : Pseudofunctor.StrongTrans F G}
    (h : f₁ = f₂) (x : Pseudofunctor.CoGrothendieck F) :
    (coGrothendieckMapIso (@eqToIso _ Pseudofunctor.StrongTrans.homCategory f₁ f₂ h)).hom.app x =
      eqToHom (congrArg (fun k => (map k).obj x) h) := by
  subst h
  rw [eqToIso_refl, eqToHom_refl, coGrothendieckMapIso_hom_app]
  simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
    CategoryTheory.Cat.Hom₂.id_app]
  exact (Pseudofunctor.CoGrothendieck.ι G x.base).map_id _

/-- A cell to a composite with the identity has the same components as a cell to the map itself. -/
theorem exists_cell_comp_id {A B : StackInGroupoids.{u}} {f g : StackInGroupoids.Hom A B}
    (e : @Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory f
      (g.vcomp (𝟙 B.toSchPseudofunctor))) :
    ∃ e' : @Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory f g,
      ∀ x, (coGrothendieckMapIso e').hom.app x = (coGrothendieckMapIso e).hom.app x := by
  let R : @Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (g.vcomp (𝟙 B.toSchPseudofunctor)) g := ρ_ (show A.toSchPseudofunctor ⟶ B.toSchPseudofunctor from g)
  refine ⟨e ≪≫ R, fun x => ?_⟩
  have hR : (coGrothendieckMapIso R).hom.app x = 𝟙 ((map g).obj x) := by
    rw [coGrothendieckMapIso_hom_app]
    exact (Pseudofunctor.CoGrothendieck.ι B.toSchPseudofunctor x.base).map_id _
  rw [coGrothendieckMapIso_trans_app, hR]
  exact Category.comp_id _

/-- The square with a map on both sides and identities on the other two has trivial components. -/
theorem squareCellComponent_unitors {W M : StackInGroupoids.{u}} (w : StackInGroupoids.Hom W M)
    (y : W.toSchPseudofunctor.CoGrothendieck) :
    squareCellComponent (𝟙 W.toSchPseudofunctor) w w (𝟙 M.toSchPseudofunctor)
      (λ_ (show W.toSchPseudofunctor ⟶ M.toSchPseudofunctor from w) ≪≫
        (ρ_ (show W.toSchPseudofunctor ⟶ M.toSchPseudofunctor from w)).symm) y =
      𝟙 ((map w).obj y) := by
  dsimp only [squareCellComponent, totalModificationComponent]
  have hL : (Pseudofunctor.CoGrothendieck.mapCompIso (𝟙 W.toSchPseudofunctor) w).inv.app y = 𝟙 _ := rfl
  have hR : (Pseudofunctor.CoGrothendieck.mapCompIso w (𝟙 M.toSchPseudofunctor)).hom.app y = 𝟙 _ := rfl
  rw [hL, hR]
  erw [Category.id_comp, Category.comp_id]
  rw [Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact (congrArg (Pseudofunctor.CoGrothendieck.ι M.toSchPseudofunctor y.base).map
    (Category.id_comp (𝟙 _))).trans
      ((Pseudofunctor.CoGrothendieck.ι M.toSchPseudofunctor y.base).map_id _)

end HodgeAtoms.Stack
