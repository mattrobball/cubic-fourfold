module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.HomCongr

public section

open CategoryTheory

namespace HodgeAtoms

/-- Transfer equivariance across separately marked source and target objects
on a Čech overlap. -/
@[blueprint "descent_morphism_across_marked_overlap"]
theorem descentMorphismAcrossMarkedOverlap
    {X Z P G R : Type*} [Category* X] [Category* Z] [Category* P] [Category* G] [Category* R]
    (L : Z ⥤ P) (p : X ⥤ P) (a b : P ⥤ R) (s t : X ⥤ G) (H : G ⥤ R)
    (θ : L ⋙ a ≅ L ⋙ b) (ca : p ⋙ a ≅ s ⋙ H) (cb : p ⋙ b ≅ t ⋙ H)
    {E K : Z} {A B : X} (jE : L.obj E ≅ p.obj A) (jK : L.obj K ≅ p.obj B)
    (α : s.obj A ≅ t.obj A) (β : s.obj B ≅ t.obj B)
    (hE : CommSq (a.mapIso jE ≪≫ ca.app A).hom (θ.hom.app E) (H.map α.hom)
      (b.mapIso jE ≪≫ cb.app A).hom)
    (hK : CommSq (a.mapIso jK ≪≫ ca.app B).hom (θ.hom.app K) (H.map β.hom)
      (b.mapIso jK ≪≫ cb.app B).hom)
    (φ : A ⟶ B) (hφ : s.map φ ≫ β.hom = α.hom ≫ t.map φ) :
    let w := (jE.homCongr jK).symm (p.map φ)
    a.map w ≫ θ.hom.app K = θ.hom.app E ≫ b.map w := by
  intro w
  have conjugate (u : P ⥤ R) (v : X ⥤ G) (c : p ⋙ u ≅ v ⋙ H) :
      ((u.mapIso jE ≪≫ c.app A).hom ≫ H.map (v.map φ)) ≫
        (u.mapIso jK ≪≫ c.app B).inv = u.map w := by
    have hn : c.hom.app A ≫ H.map (v.map φ) = u.map (p.map φ) ≫ c.hom.app B :=
      (c.hom.naturality φ).symm
    simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, Category.assoc, w, Iso.homCongr_symm, Iso.homCongr_apply,
      Iso.symm_inv, Iso.symm_hom, Functor.map_comp]
    rw [← Category.assoc (c.hom.app A), hn, Category.assoc, c.hom_inv_id_app_assoc]
  have middle : CommSq (s.map φ) α.hom β.hom (t.map φ) := ⟨hφ⟩
  have all := ((hE.horiz_comp (H.map_commSq middle)).horiz_comp hK.horiz_inv).w
  rwa [conjugate a s ca, conjugate b t cb] at all

end HodgeAtoms
