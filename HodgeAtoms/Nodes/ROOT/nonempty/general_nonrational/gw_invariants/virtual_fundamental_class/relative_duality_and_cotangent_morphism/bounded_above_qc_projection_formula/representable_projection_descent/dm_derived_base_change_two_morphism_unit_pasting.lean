module
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Whiskering

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Remove identity-pullback unit comparisons from a pasted square. -/
theorem dmUnitPastingCancel
    {S T P V X : Type*} [Category S] [Category T] [Category P] [Category V] [Category X]
    (g k : S ⥤ T) (q : T ⥤ P) (qV : T ⥤ V) (f : S ⥤ X)
    (p : X ⥤ P) (pV : X ⥤ V) (e : V ⥤ P)
    (iT : T ⥤ T) (iP : P ⥤ P) (unitT : iT ≅ 𝟭 T) (unitP : iP ≅ 𝟭 P)
    (cg : g ≅ k) (cp : pV ⋙ e ≅ p)
    (α : g ⋙ q ⟶ f ⋙ p) (γ : k ⋙ qV ⟶ f ⋙ pV)
    (ρ : (𝟭 T) ⋙ q ⟶ qV ⋙ e)
    (h :
      (Functor.whiskerRight
          (Functor.isoWhiskerLeft g unitT ≪≫ Functor.rightUnitor g ≪≫ cg).hom q ≫
        ((Functor.whiskerLeft k ρ ≫ Functor.whiskerRight γ e) ≫
          Functor.whiskerLeft f
            (cp ≪≫ (Functor.rightUnitor p).symm ≪≫
              (Functor.isoWhiskerLeft p unitP).symm).hom)) =
      (Functor.whiskerLeft g
          (Functor.isoWhiskerRight unitT q ≪≫ Functor.leftUnitor q ≪≫
            (Functor.rightUnitor q).symm ≪≫ (Functor.isoWhiskerLeft q unitP).symm).hom ≫
        Functor.whiskerRight α iP)) :
    (Functor.whiskerRight cg.hom q ≫
      ((Functor.whiskerLeft k ρ ≫ Functor.whiskerRight γ e) ≫
        Functor.whiskerLeft f cp.hom) : g ⋙ q ⟶ f ⋙ p) = α := by
  ext Z
  have hz := congr_app h Z
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc] at hz ⊢
  simp only [Category.comp_id, Functor.map_comp, Category.assoc] at hz
  have hn := unitP.inv.naturality (α.app Z)
  change α.app Z ≫ unitP.inv.app (p.obj (f.obj Z)) =
    unitP.inv.app (q.obj (g.obj Z)) ≫ iP.map (α.app Z) at hn
  rw [← hn] at hz
  simp only [Functor.comp_obj, Functor.id_obj] at hz ⊢
  simp only [Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc] at hz
  apply (cancel_mono (unitP.inv.app (p.obj (f.obj Z)))).1
  apply (cancel_epi (q.map (unitT.hom.app (g.obj Z)))).1
  simpa only [Category.assoc] using hz

end HodgeAtoms.Stack
