module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_power_frame_of_cartier.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_conormal_pullback_aux

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace HodgeAtoms

universe u
variable {X Z R V W U : Scheme.{u}}

theorem contactFrame_paste_leg (f : R ⟶ X) (s : U ⟶ R) (t : W ⟶ V) (u : V ⟶ Z)
    {a : W ⟶ U} {p : V ⟶ R} {x : Z ⟶ X}
    (ha : t ≫ p = a ≫ s) (hp : u ≫ x = p ≫ f) (hx : (t ≫ u) ≫ x = a ≫ s ≫ f)
    (M : X.Modules) :
    let c := pullbackComp a s ≪≫ pullbackCongr ha.symm ≪≫ (pullbackComp t p).symm
    let d := pullbackComp p f ≪≫ pullbackCongr hp.symm ≪≫ (pullbackComp u x).symm
    let g := pullbackComp a (s ≫ f) ≪≫ pullbackCongr hx.symm ≪≫ (pullbackComp (t ≫ u) x).symm
    c.hom.app ((pullback f).obj M) ≫ (pullback t).map (d.hom.app M) ≫
      (pullbackComp t u).hom.app ((pullback x).obj M) =
    (pullback a).map ((pullbackComp s f).hom.app M) ≫ g.hom.app M := by
  intro c d g
  have h := Stack.pullbackCompIsoOfCommSq_paste_flat a s f (s ≫ f) rfl t u (t ≫ u) rfl
    p x hp.symm ha.symm hx.symm M
  have hd : (pullbackCongr hp.symm).inv.app M = (pullbackCongr hp).hom.app M := by
    simp [pullbackCongr]
  have h' : g.hom.app M ≫ (pullbackComp t u).inv.app ((pullback x).obj M) ≫
      (pullback t).map (d.inv.app M) =
      (pullback a).map ((pullbackComp s f).inv.app M) ≫ c.hom.app ((pullback f).obj M) := by
    simp only [d, Iso.trans_inv, NatTrans.comp_app, Iso.symm_inv, Category.assoc, hd]
    simpa only [g, c, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      pullbackCompIsoOfCommSq_hom_app, pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
      Functor.comp_obj, Category.id_comp] using h
  apply (cancel_epi ((pullback a).map ((pullbackComp s f).inv.app M))).mp
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc, ← h']
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

theorem contactFrame_paste (f : R ⟶ X) (s : U ⟶ R) (t : W ⟶ V) (u : V ⟶ Z)
    {a b : W ⟶ U} {p q : V ⟶ R} {x y : Z ⟶ X}
    (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s) (hp : u ≫ x = p ≫ f) (hq : u ≫ y = q ≫ f)
    (hx : (t ≫ u) ≫ x = a ≫ s ≫ f) (hy : (t ≫ u) ≫ y = b ≫ s ≫ f)
    {M : X.Modules} (j : (pullback x).obj M ≅ (pullback y).obj M) :
    (contactAlongMark s t ha hb (contactAlongMark f u hp hq j)).hom ≫
        (pullback b).map ((pullbackComp s f).hom.app M) =
      (pullback a).map ((pullbackComp s f).hom.app M) ≫
        (contactAlongMark (s ≫ f) (t ≫ u) hx hy j).hom := by
  let d := pullbackComp q f ≪≫ pullbackCongr hq.symm ≪≫ (pullbackComp u y).symm
  let g := pullbackComp b (s ≫ f) ≪≫ pullbackCongr hy.symm ≪≫ (pullbackComp (t ≫ u) y).symm
  have h₁ := contactFrame_paste_leg f s t u ha hp hx M
  have h₂ := contactFrame_paste_leg f s t u hb hq hy M
  have hn : (pullback t).map ((pullback u).map j.hom) ≫ (pullbackComp t u).hom.app _ =
      (pullbackComp t u).hom.app _ ≫ (pullback (t ≫ u)).map j.hom :=
    (pullbackComp t u).hom.naturality j.hom
  apply (cancel_mono (g.hom.app M)).mp
  rw [Category.assoc, ← h₂, Category.assoc, contactPowerMark_eq, contactPowerMark_eq,
    contactPowerMark_eq]
  simp only [g, Functor.map_comp, Iso.inv_hom_id_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [Category.comp_id]
  have hcancel : (pullback t).map (d.inv.app M) ≫ (pullback t).map (d.hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  rw [reassoc_of% hcancel, hn]
  dsimp only at h₁
  simp only [← Category.assoc] at h₁ ⊢
  rw [h₁]

end HodgeAtoms
