module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_arm
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)
local notation "atP(" f "," T "," m ")" => (Pseudofunctor.StrongTrans.app f T).toFunctor.obj m
local notation "ev(" f "," T "," m ")" => (Pseudofunctor.StrongTrans.Hom.as f |>.app T).toNatTrans.app m

/-- The comparison through the first projection also computes the
comparison through the second projection on the lifted object. -/
theorem coneSpecialization_pairEquality {P Q D S : Type 1}
    [Category.{0} P] [Category.{0} Q] [Category.{0} D] [Category.{0} S]
    (L : P ⥤ S) (A : Q ⥤ S) (s : D ⥤ P) (h : D ⥤ Q)
    (c : s ⋙ L ≅ h ⋙ A) {x : P} {y : Q} {X Y : S}
    (b : L.obj x ≅ X) (a : A.obj y ≅ Y) (v : X ⟶ Y)
    {r w : D} (hr : r = w) (f : s.obj r ≅ x) (g : h.obj r ≅ y)
    (hc : ∀ (i : x ⟶ s.obj w) (j : y ⟶ h.obj w),
      L.map i ≫ c.hom.app w = (b.hom ≫ v ≫ a.inv) ≫ A.map j) :
    A.map g.hom ≫ a.hom = c.inv.app r ≫ L.map f.hom ≫ b.hom ≫ v := by
  subst w
  have e := congrArg (fun z => L.map f.hom ≫ z ≫ A.map g.hom ≫ a.hom) (hc f.inv g.inv)
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at e
  exact (cancel_epi (c.hom.app r)).mp (by rw [Iso.hom_inv_id_app_assoc]; exact e)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of points in the two-fibre product gives a single
over-target cell satisfying both fibrewise chart criteria. -/
theorem coneSpecialization_pairArms {P Q D V Y U B X S : SchPseudofunctor.{0}}
    (L : P ⟶ S) (A : Q ⟶ S) (p : X ⟶ S)
    (x : V ⟶ P) (y : V ⟶ Q) (ξ η : V ⟶ X) (cV : ξ ≅ η)
    (C₂ : x ≫ L ≅ ξ ≫ p) (C₁ : y ≫ A ≅ η ≫ p)
    (s : D ⟶ P) (h : D ⟶ Q) (cD : s ≫ L ≅ h ≫ A)
    (q : Y ⟶ V) (w : Y ⟶ D) (u : U ⟶ Y) (j : U ⟶ B) (t : B ⟶ D)
    (ht : j ≫ t = u ≫ w)
    (thinP : ∀ T (a b : P.obj T) (f g : a ⟶ b), f = g)
    (thinQ : ∀ T (a b : Q.obj T) (f g : a ⟶ b), f = g) :
    let H := u ≫ q
    let c := C₂ ≪≫ whiskerRightIso cV p ≪≫ C₁.symm
    ∀ (d₂ : j ≫ t ≫ s ≅ H ≫ x) (d₁ : j ≫ t ≫ h ≅ H ≫ y),
    (∀ T (m : Y.obj T) (a : atP(x,T,atP(q,T,m)) ⟶ atP(s,T,atP(w,T,m)))
        (b : atP(y,T,atP(q,T,m)) ⟶ atP(h,T,atP(w,T,m))),
      (L.app T).toFunctor.map a ≫ ev(cD.hom,T,atP(w,T,m)) =
        ev(c.hom,T,atP(q,T,m)) ≫ (A.app T).toFunctor.map b) →
    ∃ z : j ≫ t ≫ h ≫ A ≅ (H ≫ η) ≫ p,
      (∀ T (m : U.obj T) (gap : atP(h,T,atP(t,T,atP(j,T,m))) ⟶ atP(y,T,atP(H,T,m))),
        ev(z.hom,T,m) = ev((Iso.refl (t ≫ h ≫ A)).hom,T,atP(j,T,m)) ≫
          (A.app T).toFunctor.map gap ≫ ev(C₁.hom,T,atP(H,T,m)) ≫
            (p.app T).toFunctor.map (ev((Iso.refl (H ≫ η)).inv,T,m))) ∧
      (∀ T (m : U.obj T) (gap : atP(s,T,atP(t,T,atP(j,T,m))) ⟶ atP(x,T,atP(H,T,m))),
        ev(z.hom,T,m) = ev((whiskerLeftIso t cD.symm).hom,T,atP(j,T,m)) ≫
          (L.app T).toFunctor.map gap ≫ ev(C₂.hom,T,atP(H,T,m)) ≫
            (p.app T).toFunctor.map (ev((whiskerLeftIso H cV.symm).inv,T,m))) := by
  intro H c d₂ d₁ hc
  let z := whiskerLeftIso j (α_ t h A).symm ≪≫ (α_ j (t ≫ h) A).symm ≪≫
    whiskerRightIso d₁ A ≪≫ α_ H y A ≪≫ whiskerLeftIso H C₁ ≪≫ (α_ H η p).symm
  have hz (T) (m : U.obj T) :
      ev(z.hom,T,m) = (A.app T).toFunctor.map (ev(d₁.hom,T,m)) ≫ ev(C₁.hom,T,atP(H,T,m)) := by
    dsimp only [z]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app, Pseudofunctor.StrongTrans.associator_inv_as_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app, Cat.associator_inv_app]
    dsimp
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
  refine ⟨z,?_,?_⟩
  · intro T m gap
    rw [hz, thinQ T _ _ gap (ev(d₁.hom,T,m))]
    change _ = 𝟙 _ ≫ _ ≫ _ ≫ (p.app T).toFunctor.map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  · intro T m gap
    rw [hz, thinP T _ _ gap (ev(d₂.hom,T,m))]
    have ht' : atP(t,T,atP(j,T,m)) = atP(w,T,atP(u,T,m)) :=
      congrArg (fun g : U ⟶ D => atP(g,T,m)) ht
    have he := hc T (atP(u,T,m))
    dsimp only [c] at he
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, Cat.whiskerRight_app] at he
    have hh := coneSpecialization_pairEquality (L.app T).toFunctor (A.app T).toFunctor
      (s.app T).toFunctor (h.app T).toFunctor (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cD T))
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp C₂ T)).app (atP(H,T,m)))
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp C₁ T)).app (atP(H,T,m)))
      ((p.app T).toFunctor.map (ev(cV.hom,T,atP(H,T,m)))) ht'
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d₂ T)).app m)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d₁ T)).app m) (by
        simpa only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Iso.app_hom, Iso.app_inv,
          Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using! he)
    simpa only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Iso.app_hom, Iso.app_inv,
      Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app] using hh

end HodgeAtoms.Stack
