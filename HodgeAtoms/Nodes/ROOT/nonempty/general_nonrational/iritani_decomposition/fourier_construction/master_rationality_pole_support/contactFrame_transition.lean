module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_power_frame_of_cartier.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace HodgeAtoms

universe u
variable {X Z R V W U : Scheme.{u}}

theorem contactFrame_base_change (a : W ⟶ U) (F : U ⟶ X) (x : Z ⟶ X) (v : W ⟶ Z)
    (g : W ⟶ X) (h : a ≫ F = g) (h' : v ≫ x = g) (M : X.Modules)
    {N : U.Modules} {P : W.Modules}
    (e : N ≅ (pullback F).obj M) (l : P ≅ (pullback g).obj M)
    (r : (pullback a).obj N ≅ P)
    (hr : r.hom ≫ l.hom = (pullback a).map e.hom ≫
      (pullbackComp a F).hom.app M ≫ (pullbackCongr h).hom.app M) :
    (pullback a).map e.inv ≫ r.hom ≫ l.hom ≫ (pullbackCongr h'.symm).hom.app M ≫
      (pullbackComp v x).inv.app M =
    (pullbackComp a F ≪≫ pullbackCongr (h.trans h'.symm) ≪≫ (pullbackComp v x).symm).hom.app M := by
  rw [← Category.assoc r.hom, hr]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, pullbackCongr,
    eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]

theorem contactFrame_transition (f : R ⟶ X) (s : U ⟶ R) (t : W ⟶ V) (u : V ⟶ Z)
    {a b : W ⟶ U} {p q : V ⟶ R} {x y : Z ⟶ X}
    (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s) (hp : u ≫ x = p ≫ f) (hq : u ≫ y = q ≫ f)
    {M : X.Modules} (j : (pullback x).obj M ≅ (pullback y).obj M)
    {N : U.Modules} {P : W.Modules} (F : U ⟶ X) (he : F = s ≫ f)
    (e : N ≅ (pullback F).obj M)
    (ra : (pullback a).obj N ≅ P) (rb : (pullback b).obj N ≅ P)
    (g h : W ⟶ X) (l : P ≅ (pullback g).obj M) (r : P ≅ (pullback h).obj M)
    (h₁ : a ≫ F = g) (h₂ : b ≫ F = h)
    (hl : ra.hom ≫ l.hom = (pullback a).map e.hom ≫
      (pullbackComp a F).hom.app M ≫ (pullbackCongr h₁).hom.app M)
    (hr : rb.hom ≫ r.hom = (pullback b).map e.hom ≫
      (pullbackComp b F).hom.app M ≫ (pullbackCongr h₂).hom.app M)
    (hx : (t ≫ u) ≫ x = g) (hy : (t ≫ u) ≫ y = h)
    (hc : l.hom ≫ (pullbackCongr hx.symm).hom.app M ≫
      (pullbackComp (t ≫ u) x).inv.app M ≫ (pullback (t ≫ u)).map j.hom ≫
      (pullbackComp (t ≫ u) y).hom.app M ≫ (pullbackCongr hy).hom.app M = r.hom) :
    let d := (pullbackComp s f).app M ≪≫ (pullbackCongr he.symm).app M ≪≫ e.symm
    (pullback a).map d.hom ≫ ra.hom = (contactAlongMark s t ha hb (contactAlongMark f u hp hq j)).hom ≫
      (pullback b).map d.hom ≫ rb.hom := by
  subst F
  intro d
  have h₃ := contactFrame_base_change a (s ≫ f) x (t ≫ u) g h₁ hx M e l ra hl
  have h₄ := contactFrame_base_change b (s ≫ f) y (t ≫ u) h h₂ hy M e r rb hr
  have hc' : l.hom ≫ (pullbackCongr hx.symm).hom.app M ≫
      (pullbackComp (t ≫ u) x).inv.app M ≫ (pullback (t ≫ u)).map j.hom =
      r.hom ≫ (pullbackCongr hy.symm).hom.app M ≫ (pullbackComp (t ≫ u) y).inv.app M := by
    rw [← hc]
    simp only [Category.assoc, pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]
  have h₅ := contactFrame_paste f s t u ha hb hp hq (hx.trans h₁.symm) (hy.trans h₂.symm) j
  have hd : d.hom = (pullbackComp s f).hom.app M ≫ e.inv := by
    simp [d, pullbackCongr]
  rw [hd, Functor.map_comp, Functor.map_comp]
  apply (cancel_mono (r.hom ≫ (pullbackCongr hy.symm).hom.app M ≫
    (pullbackComp (t ≫ u) y).inv.app M)).mp
  simp only [Category.assoc]
  rw [h₄, ← hc']
  rw [reassoc_of% h₃, ← Category.assoc (contactAlongMark _ _ ha hb _).hom, h₅,
    contactPowerMark_eq]
  simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]

end HodgeAtoms
