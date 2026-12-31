module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_pasting
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)
local notation "atP(" f "," T "," m ")" => (Pseudofunctor.StrongTrans.app f T).toFunctor.obj m
local notation "ev(" f "," T "," m ")" => (Pseudofunctor.StrongTrans.Hom.as f |>.app T).toNatTrans.app m

set_option backward.isDefEq.respectTransparency false in
/-- Reassociate the source and ambient maps in one arm of a comparison.
The pointwise condition only sees the comparison at the chosen centre. -/
theorem coneSpecialization_chartArm {U V P Q D Y X S : SchPseudofunctor.{0}}
    (p : X ⟶ S) (i : U ⟶ P) (j : V ⟶ Q)
    (x : U ⟶ X) (y : V ⟶ X) (f : P ⟶ S) (g : Q ⟶ S)
    (w : i ≫ f ≅ x ≫ p) (z : j ≫ g ≅ y ≫ p)
    (u : Y ⟶ U) (s : D ⟶ P) (H : V ⟶ Y) (R : Q ⟶ D)
    (I : Y ⟶ P) (hi : I = u ≫ i) (h : V ⟶ U) (hh : H ≫ u = h)
    (r : Q ⟶ P) (hr : R ≫ s = r)
    (a : y ≅ H ≫ u ≫ x) (b : g ≅ R ≫ s ≫ f) :
    let C := whiskerRightIso (eqToIso hi) f ≪≫ α_ u i f ≪≫
      whiskerLeftIso u w ≪≫ (α_ u x p).symm
    let a' := a ≪≫ (α_ H u x).symm ≪≫ whiskerRightIso (eqToIso hh) x
    let b' := b ≪≫ (α_ R s f).symm ≪≫ whiskerRightIso (eqToIso hr) f
    (∀ T (m : V.obj T) (gap : atP(s,T,atP(R,T,atP(j,T,m))) ⟶ atP(I,T,atP(H,T,m))),
      ev(z.hom,T,m) = ev(b.hom,T,atP(j,T,m)) ≫ (f.app T).toFunctor.map gap ≫
        ev(C.hom,T,atP(H,T,m)) ≫ (p.app T).toFunctor.map (ev(a.inv,T,m))) →
    ∀ T (m : V.obj T) (gap : atP(r,T,atP(j,T,m)) ⟶ atP(i,T,atP(h,T,m))),
      ev(z.hom,T,m) = ev(b'.hom,T,atP(j,T,m)) ≫ (f.app T).toFunctor.map gap ≫
        ev(w.hom,T,atP(h,T,m)) ≫ (p.app T).toFunctor.map (ev(a'.inv,T,m)) := by
  subst I h r
  intro C a' b' he T m gap
  have key := he T m gap
  dsimp only [C,a',b'] at key ⊢
  simp only [eqToIso_refl, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv,
    Iso.refl_hom, Iso.refl_inv, id_whiskerRight,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app, Pseudofunctor.StrongTrans.associator_inv_as_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.associator_hom_app, Cat.associator_inv_app,
    Category.id_comp,Category.comp_id] at key ⊢
  dsimp at key ⊢
  repeat erw [Category.id_comp] at key
  repeat erw [Category.comp_id] at key
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact key
end HodgeAtoms.Stack
