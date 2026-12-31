module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_arms
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)
local notation "atP(" f "," T "," m ")" => (Pseudofunctor.StrongTrans.app f T).toFunctor.obj m
local notation "ev(" f "," T "," m ")" => (Pseudofunctor.StrongTrans.Hom.as f |>.app T).toNatTrans.app m
variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
local notation "ss(" U ")" => (schemeStack U).toSchPseudofunctor
open TauCeti.Stack (twoFiberProduct)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The lifted pair gives a common over-target cell satisfying both fibre equations. -/
theorem coneSpecialization_pairChart {V P Q : Scheme.{0}}
    (L : ss(P) ⟶ S.toSchPseudofunctor) (A : ss(Q) ⟶ S.toSchPseudofunctor)
    (x : V ⟶ P) (y : V ⟶ Q)
    (ξ η : ss(V) ⟶ X.toSchPseudofunctor) (cV : ξ ≅ η)
    (C₂ : sm(x) ≫ L ≅ ξ ≫ p) (C₁ : sm(y) ≫ A ≅ η ≫ p) :
    ∃ e : (L.app ⟨op V⟩).toFunctor.obj (schemePt x) ≅ (A.app ⟨op V⟩).toFunctor.obj (schemePt y),
    let z : (twoFiberProduct.{1,0} L A).obj ⟨op V⟩ := ⟨schemePt x,schemePt y,e⟩
    ∀ {D : Scheme.{0}} (h : D ⟶ Q) (s : D ⟶ P) (cD : sm(s) ≫ L ≅ sm(h) ≫ A)
      {Y : Scheme.{0}} (q : Y ⟶ V) (w : Y ⟶ D),
      w ≫ s = q ≫ x → w ≫ h = q ≫ y →
      Nonempty ((twoFiberProduct.map.{1,0} L A q.op).obj z ≅
        ((twoFiberProduct.lift.{1,0} L A sm(s) sm(h) cD).app ⟨op Y⟩).toFunctor.obj (schemePt w)) →
    ∀ {B W : Scheme.{0}} (j : W ⟶ B) (u : W ⟶ Y)
      (t : B ⟶ D), j ≫ t = u ≫ w →
    let H := sm(u) ≫ sm(q)
    let src := H ≫ η
    let tgt := sm(t) ≫ sm(h) ≫ A
    ∃ o : sm(j) ≫ tgt ≅ src ≫ p,
      (∀ T (m : ss(W).obj T) (gap : atP(sm(h),T,atP(sm(t),T,atP(sm(j),T,m))) ⟶ atP(sm(y),T,atP(H,T,m))),
        ev(o.hom,T,m) = ev((Iso.refl tgt).hom,T,atP(sm(j),T,m)) ≫
          (A.app T).toFunctor.map gap ≫ ev(C₁.hom,T,atP(H,T,m)) ≫
            (p.app T).toFunctor.map (ev((Iso.refl src).inv,T,m))) ∧
      (∀ T (m : ss(W).obj T) (gap : atP(sm(s),T,atP(sm(t),T,atP(sm(j),T,m))) ⟶ atP(sm(x),T,atP(H,T,m))),
        ev(o.hom,T,m) = ev((whiskerLeftIso sm(t) cD.symm).hom,T,atP(sm(j),T,m)) ≫
          (L.app T).toFunctor.map gap ≫ ev(C₂.hom,T,atP(H,T,m)) ≫
            (p.app T).toFunctor.map (ev((whiskerLeftIso H cV.symm).inv,T,m))) := by
  obtain ⟨e,he⟩ := coneSpecialization_pairCell (S := S) L A x y (C₂ ≪≫ whiskerRightIso cV p ≪≫ C₁.symm)
  refine ⟨e,?_⟩
  intro z D h s cD Y q w es eh hi B W j u t ht H src tgt
  have hu : H = sm(u ≫ q) := (schemeStackMap_comp_eq u q).symm
  have left (Z : Scheme.{0}) (f : V ⟶ Z) : H ≫ sm(f) = sm(u ≫ q ≫ f) := by
    rw [hu, ← Category.assoc, schemeStackMap_comp_eq (u ≫ q) f]
    rfl
  have right (Z : Scheme.{0}) (f : D ⟶ Z) : sm(t) ≫ sm(f) = sm(t ≫ f) :=
    (schemeStackMap_comp_eq t f).symm
  have base : sm(j) ≫ sm(t) = sm(u) ≫ sm(w) := by
    rw [← show sm(j ≫ t) = sm(j) ≫ sm(t) from schemeStackMap_comp_eq j t, ht]
    exact schemeStackMap_comp_eq _ _
  have path {Z : Scheme.{0}} (f : D ⟶ Z) (g : V ⟶ Z) (hf : w ≫ f = q ≫ g) :
      sm(j) ≫ sm(t) ≫ sm(f) ≅ H ≫ sm(g) :=
    eqToIso (by
      rw [right, left, ← show sm(j ≫ t ≫ f) = sm(j) ≫ sm(t ≫ f) from schemeStackMap_comp_eq _ _,
        ← Category.assoc, ht, Category.assoc, hf])
  exact coneSpecialization_pairArms L A p sm(x) sm(y) ξ η cV C₂ C₁
    sm(s) sm(h) cD sm(q) sm(w) sm(u) sm(j) sm(t) base
    (fun _ a b _ _ => Discrete.hom_eq (X := a.down) (Y := b.down))
    (fun _ a b _ _ => Discrete.hom_eq (X := a.down) (Y := b.down))
    (path s x es) (path h y eh) (he s h cD q w hi)
end HodgeAtoms.Stack
