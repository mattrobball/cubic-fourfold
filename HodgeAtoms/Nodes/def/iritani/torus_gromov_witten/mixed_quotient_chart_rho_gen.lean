module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import Mathlib.CategoryTheory.Functor.Const
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Abstract natural transformation from `(cF ⋙ F₁ ⋙ F₂) ⋙ F₃` to the constant functor at `t`,
assembled from `e1 : Q ⋙ Sig ≅ F₁ ⋙ F₂ ⋙ F₃`, `e2 : cF ⋙ Q ≅ bZ ⋙ cl`, `toId : bZ ⟶ const b`,
and `e : Sig.obj (cl.obj b) ≅ t`. -/
def mixedChartRhoGen {C D M₁ M₂ E B T : Type*}
    [Category C] [Category D] [Category M₁] [Category M₂] [Category E] [Category B] [Category T]
    (cF : C ⥤ D) (F₁ : D ⥤ M₁) (F₂ : M₁ ⥤ M₂) (F₃ : M₂ ⥤ T)
    (Q : D ⥤ E) (Sig : E ⥤ T) (bZ : C ⥤ B) (cl : B ⥤ E)
    (e1 : Q ⋙ Sig ≅ F₁ ⋙ F₂ ⋙ F₃)
    (e2 : cF ⋙ Q ≅ bZ ⋙ cl)
    (b : B) (t : T) (toId : bZ ⟶ (Functor.const C).obj b)
    (e : Sig.obj (cl.obj b) ≅ t) :
    (cF ⋙ F₁ ⋙ F₂) ⋙ F₃ ⟶ (Functor.const C).obj t where
  app x :=
    e1.inv.app (cF.obj x) ≫
      Sig.map (e2.hom.app x) ≫
      Sig.map (cl.map (toId.app x)) ≫
      e.hom
  naturality {x y} α := by
    have h1 : F₃.map (F₂.map (F₁.map (cF.map α))) ≫ e1.inv.app (cF.obj y) =
        e1.inv.app (cF.obj x) ≫ Sig.map (Q.map (cF.map α)) :=
      e1.inv.naturality (cF.map α)
    have h2 : Q.map (cF.map α) ≫ e2.hom.app y =
        e2.hom.app x ≫ cl.map (bZ.map α) :=
      e2.hom.naturality α
    have h3 : bZ.map α ≫ toId.app y = toId.app x :=
      (toId.naturality α).trans (Category.comp_id (toId.app x))
    calc F₃.map (F₂.map (F₁.map (cF.map α))) ≫
          (e1.inv.app (cF.obj y) ≫ Sig.map (e2.hom.app y) ≫
            Sig.map (cl.map (toId.app y)) ≫ e.hom)
        = (F₃.map (F₂.map (F₁.map (cF.map α))) ≫ e1.inv.app (cF.obj y)) ≫
            Sig.map (e2.hom.app y) ≫ Sig.map (cl.map (toId.app y)) ≫ e.hom := by
          simp only [Category.assoc]
      _ = e1.inv.app (cF.obj x) ≫
            (Sig.map (Q.map (cF.map α)) ≫ Sig.map (e2.hom.app y)) ≫
            Sig.map (cl.map (toId.app y)) ≫ e.hom := by
          rw [h1]; simp only [Category.assoc]
      _ = e1.inv.app (cF.obj x) ≫ Sig.map (e2.hom.app x) ≫
            (Sig.map (cl.map (bZ.map α)) ≫ Sig.map (cl.map (toId.app y))) ≫ e.hom := by
          rw [← Functor.map_comp, h2, Functor.map_comp]; simp only [Category.assoc]
      _ = e1.inv.app (cF.obj x) ≫ Sig.map (e2.hom.app x) ≫
            Sig.map (cl.map (toId.app x)) ≫ e.hom := by
          rw [← Functor.map_comp, ← Functor.map_comp, h3]
      _ = (e1.inv.app (cF.obj x) ≫ Sig.map (e2.hom.app x) ≫
            Sig.map (cl.map (toId.app x)) ≫ e.hom) ≫ 𝟙 t :=
          (Category.comp_id _).symm

/-- Componentwise formula for `mixedChartRhoGen`. -/
theorem mixedChartRhoGen_app {C D M₁ M₂ E B T : Type*}
    [Category C] [Category D] [Category M₁] [Category M₂] [Category E] [Category B] [Category T]
    (cF : C ⥤ D) (F₁ : D ⥤ M₁) (F₂ : M₁ ⥤ M₂) (F₃ : M₂ ⥤ T)
    (Q : D ⥤ E) (Sig : E ⥤ T) (bZ : C ⥤ B) (cl : B ⥤ E)
    (e1 : Q ⋙ Sig ≅ F₁ ⋙ F₂ ⋙ F₃)
    (e2 : cF ⋙ Q ≅ bZ ⋙ cl)
    (b : B) (t : T) (toId : bZ ⟶ (Functor.const C).obj b)
    (e : Sig.obj (cl.obj b) ≅ t) (x : C) :
    (mixedChartRhoGen cF F₁ F₂ F₃ Q Sig bZ cl e1 e2 b t toId e).app x =
      e1.inv.app (cF.obj x) ≫
        Sig.map (e2.hom.app x) ≫
        Sig.map (cl.map (toId.app x)) ≫
        e.hom := by
  rfl

/-- Canonical natural isomorphism `map cF ⋙ map f ≅ map (twoFiberProduct.snd f g) ⋙ map g`
for any 2-fibre product of pseudofunctors `F ⟶ H ⟵ G` and `cF = twoFiberProduct.fst f g`. -/
def twoFiberProductCoGrothendieckIso {F G H : SchPseudofunctor.{0}}
    (f : F ⟶ H) (g : G ⟶ H)
    (cF : TauCeti.Stack.twoFiberProduct f g ⟶ F)
    (hcF : cF = TauCeti.Stack.twoFiberProduct.fst f g) :
    map cF ⋙ map f ≅ map (TauCeti.Stack.twoFiberProduct.snd f g) ⋙ map g :=
  eqToIso (congrArg (fun h => map h ⋙ map f) hcF) ≪≫
  (Pseudofunctor.CoGrothendieck.mapCompIso (TauCeti.Stack.twoFiberProduct.fst f g) f).symm ≪≫
  coGrothendieckMapIso (TauCeti.Stack.twoFiberProduct.iso f g) ≪≫
  Pseudofunctor.CoGrothendieck.mapCompIso (TauCeti.Stack.twoFiberProduct.snd f g) g

/-- Componentwise formula for `twoFiberProductCoGrothendieckIso`. -/
theorem twoFiberProductCoGrothendieckIso_hom_app {F G H : SchPseudofunctor.{0}}
    (f : F ⟶ H) (g : G ⟶ H)
    (cF : TauCeti.Stack.twoFiberProduct f g ⟶ F)
    (hcF : cF = TauCeti.Stack.twoFiberProduct.fst f g)
    (x : (TauCeti.Stack.twoFiberProduct f g).CoGrothendieck) :
    (twoFiberProductCoGrothendieckIso f g cF hcF).hom.app x =
      eqToHom (congrArg (fun h => (map h ⋙ map f).obj x) hcF) ≫
      (Pseudofunctor.CoGrothendieck.ι H x.base).map x.fiber.iso.hom := by
  subst hcF
  dsimp only [twoFiberProductCoGrothendieckIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    eqToIso.hom]
  have h1 : (Pseudofunctor.CoGrothendieck.mapCompIso
      (TauCeti.Stack.twoFiberProduct.fst f g) f).inv.app x = 𝟙 _ := rfl
  have h2 : (Pseudofunctor.CoGrothendieck.mapCompIso
      (TauCeti.Stack.twoFiberProduct.snd f g) g).hom.app x = 𝟙 _ := rfl
  rw [eqToHom_refl, NatTrans.id_app, h1, h2, coGrothendieckMapIso_hom_app]
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.id_comp]
  rfl

end HodgeAtoms
