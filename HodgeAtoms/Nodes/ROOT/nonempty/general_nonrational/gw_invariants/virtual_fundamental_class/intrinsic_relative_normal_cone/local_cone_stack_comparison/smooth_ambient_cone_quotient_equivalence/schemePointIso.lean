module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u v₁ u₁

private theorem app_naturality {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{v₁, u₁}} (t : F ⟶ G) {a b c : B}
    (p : a ⟶ b) (q : b ⟶ c) (k : a ⟶ c) (hk : k = p ≫ q) (x : F.obj a) (y : F.obj b) (z : F.obj c)
    (α : y ⟶ (F.map p).toFunctor.obj x) (β : z ⟶ (F.map k).toFunctor.obj x)
    (γ : z ⟶ (F.map q).toFunctor.obj y) (hF : ∀ (w : F.obj c) (s s' : z ⟶ w), s = s') :
    ((t.app c).toFunctor.map β ≫ (t.naturality k).hom.toNatTrans.app x) ≫
        (G.mapComp' p q k hk.symm).hom.toNatTrans.app ((t.app a).toFunctor.obj x) =
      ((t.app c).toFunctor.map γ ≫ (t.naturality q).hom.toNatTrans.app y) ≫
        (G.map q).toFunctor.map ((t.app b).toFunctor.map α ≫ (t.naturality p).hom.toNatTrans.app x) := by
  subst hk
  have h2 := (t.naturality q).hom.toNatTrans.naturality α
  have h4 : (t.app c).toFunctor.map β ≫ (t.app c).toFunctor.map ((F.mapComp p q).hom.toNatTrans.app x) =
      (t.app c).toFunctor.map γ ≫ (t.app c).toFunctor.map ((F.map q).toFunctor.map α) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (t.app c).toFunctor.map (hF _ _ _)
  have h5 : (G.mapComp p q).inv.toNatTrans.app ((t.app a).toFunctor.obj x) ≫
      (G.mapComp p q).hom.toNatTrans.app ((t.app a).toFunctor.obj x) = 𝟙 _ :=
    Cat.Hom.inv_hom_id_toNatTrans_app (G.mapComp p q) _
  rw [Pseudofunctor.mapComp'_eq_mapComp, t.naturality_comp_hom_app p q x, Functor.map_comp]
  simp only [Category.assoc]
  rw [h5]
  erw [Category.comp_id]
  rw [← Category.assoc, h4, Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1


private theorem schemeStack_subsingleton {T : Scheme.{u}} (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (a b : (schemeStack T).toSchPseudofunctor.obj V) (p q : a ⟶ b) : p = q :=
  Discrete.hom_eq (X := a.down) (Y := b.down)

/-- The value of `t` at a point `u` is the pullback along `u` of its value at the identity. -/
def schemePointIso {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ G) {b : Scheme.{u}} (v : b ⟶ T) :
    (t.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk v)) ≅
      (G.map v.op.toLoc).toFunctor.obj ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
  (t.app ⟨op b⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun w : b ⟶ T => (ULift.up (Discrete.mk w) :
        (schemeStack T).toSchPseudofunctor.obj ⟨op b⟩)) (Category.comp_id v).symm)) ≪≫
    (Cat.Hom.toNatIso (t.naturality v.op.toLoc)).app (ULift.up (Discrete.mk (𝟙 T)))

theorem schemePointIso_comp {T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ G) {b b' : Scheme.{u}} (v : b ⟶ T) (f : b' ⟶ b) :
    (schemePointIso t (f ≫ v)).hom ≫
        (G.mapComp' v.op.toLoc f.op.toLoc (f ≫ v).op.toLoc rfl).hom.toNatTrans.app _ =
      (t.naturality f.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk v)) ≫
        (G.map f.op.toLoc).toFunctor.map (schemePointIso t v).hom := by
  have h := app_naturality t v.op.toLoc f.op.toLoc (f ≫ v).op.toLoc rfl
    (ULift.up (Discrete.mk (𝟙 T))) (ULift.up (Discrete.mk v)) (ULift.up (Discrete.mk (f ≫ v)))
    (eqToHom (congrArg (fun w : b ⟶ T => (ULift.up (Discrete.mk w) :
        (schemeStack T).toSchPseudofunctor.obj ⟨op b⟩)) (Category.comp_id v).symm))
    (eqToHom (congrArg (fun w : b' ⟶ T => (ULift.up (Discrete.mk w) :
        (schemeStack T).toSchPseudofunctor.obj ⟨op b'⟩)) (Category.comp_id (f ≫ v)).symm))
    (𝟙 _) (fun w s s' => schemeStack_subsingleton (T := T) ⟨op b'⟩ _ _ s s')
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

end HodgeAtoms.Stack
