module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.cube_value
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.cube_paste

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On an included pair the cube map evaluates by composing the two
identifications in the category common to both presentations. -/
theorem twoFiberProductCubeMap_reindex_eq
    {M₁ M₂ A₁ A₂ C₁ C₂ B₁ B₂ : SchPseudofunctor.{0}}
    (P : M₂ ⟶ A₂) (Q : M₁ ⟶ A₁) (p : A₂ ⟶ B₂) (q : A₁ ⟶ B₁)
    (q₁ : C₁ ⟶ B₁) (q₂ : C₂ ⟶ B₂)
    (m : M₂ ⟶ M₁) (c : C₂ ⟶ C₁) (f : A₂ ⟶ A₁) (g : B₂ ⟶ B₁)
    (e : f ≫ q ≅ p ≫ g) (d : c ≫ q₁ ≅ q₂ ≫ g)
    (E : m ≫ Q ≫ q ≅ (P ≫ p) ≫ g)
    {Y : Scheme.{0}} (F : twoFiberProduct (Q ≫ q) q₁ ⟶ (schemeStack Y).toSchPseudofunctor)
    (T : Scheme.{0}) {D : Type 1} [Category.{0} D] :
    let U := (show LocallyDiscrete Scheme.{0}ᵒᵖ from ⟨op T⟩)
    ∀ (j : D ⥤ B₂.obj U) (k : D ⥤ B₁.obj U) (J : j ⋙ (g.app U).toFunctor ≅ k)
      (z : M₂.obj U) (x : A₂.obj U) (x' : A₁.obj U) (y : C₂.obj U) (y' : C₁.obj U)
      (a a' o : D)
      (l : (Q.app U).toFunctor.obj ((m.app U).toFunctor.obj z) ≅
        (f.app U).toFunctor.obj ((P.app U).toFunctor.obj z))
      (u : (P.app U).toFunctor.obj z ≅ x) (v : (f.app U).toFunctor.obj x ≅ x')
      (r : (p.app U).toFunctor.obj x ≅ j.obj a) (s : (q.app U).toFunctor.obj x' ≅ k.obj a')
      (t : (q₂.app U).toFunctor.obj y ≅ j.obj o) (w : (q₁.app U).toFunctor.obj y' ≅ k.obj o)
      (h : (c.app U).toFunctor.obj y ≅ y') (δ : a' ≅ a) (α : a ≅ o),
      (E.hom.as.app U).toNatTrans.app z = (q.app U).toFunctor.map l.hom ≫
        (e.hom.as.app U).toNatTrans.app ((P.app U).toFunctor.obj z) →
      (e.hom.as.app U).toNatTrans.app x = (q.app U).toFunctor.map v.hom ≫
        s.hom ≫ k.map δ.hom ≫ J.inv.app a ≫ (g.app U).toFunctor.map r.inv →
      (d.hom.as.app U).toNatTrans.app y = (q₁.app U).toFunctor.map h.hom ≫
        w.hom ≫ J.inv.app o ≫ (g.app U).toFunctor.map t.inv →
      ∃ u' : (Q.app U).toFunctor.obj ((m.app U).toFunctor.obj z) ≅ x',
        (((twoFiberProductCubeMap (Q ≫ q) q₁ (P ≫ p) q₂ m c g E d ≫ F).app U).toFunctor.obj
          ⟨z,y,(p.app U).toFunctor.mapIso u ≪≫ r ≪≫ j.mapIso α ≪≫ t.symm⟩).down.as =
        ((F.app U).toFunctor.obj ⟨(m.app U).toFunctor.obj z, y',
          (q.app U).toFunctor.mapIso u' ≪≫ s ≪≫ k.mapIso (δ ≪≫ α) ≪≫ w.symm⟩).down.as := by
  intro U j k J z x x' y y' a a' o l u v r s t w h δ α hE he hd
  let u' := l ≪≫ (f.app U).toFunctor.mapIso u ≪≫ v
  refine ⟨u', twoFiberProductCubeMap_object_eq (Q ≫ q) q₁ (P ≫ p) q₂ m c g E d F T
    ⟨z,y,(p.app U).toFunctor.mapIso u ≪≫ r ≪≫ j.mapIso α ≪≫ t.symm⟩ y'
    ((q.app U).toFunctor.mapIso u' ≪≫ s ≪≫ k.mapIso (δ ≪≫ α) ≪≫ w.symm) h ?_⟩
  let e' := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e U)
  let d' := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d U)).app y
  have h₁ : e'.hom.app x = _ := (show e'.hom.app x =
      (e.hom.as.app U).toNatTrans.app x by
    simp only [e', Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]).trans he
  have h₂ : d'.hom = _ := (show d'.hom = (d.hom.as.app U).toNatTrans.app y by
    simp only [d', Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]).trans hd
  have hh := categoricalPullback_reindex_paste (p.app U).toFunctor (q.app U).toFunctor
    (f.app U).toFunctor (g.app U).toFunctor e' j k J l u v r s t w d'
    ((q₁.app U).toFunctor.mapIso h) δ α h₁ h₂
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    e', d', Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
    Pseudofunctor.StrongTrans.isoApp_inv, Category.assoc] at hh
  erw [hE, Category.assoc]
  exact hh

end HodgeAtoms.Stack
