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
local notation "ov(" W ")" => (whiskerRightIso (B := SchPseudofunctor.{0})
  (eqToIso (HodgeAtoms.schemeStackMap_def (RelativeConeEmbeddingChart.i W)))
  (RelativeConeEmbeddingChart.toTarget W) ≪≫ (RelativeConeEmbeddingChart.overTarget W))
variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
local notation "ss(" U ")" => (schemeStack U).toSchPseudofunctor
local notation "src(" W ")" => (show ss(RelativeConeEmbeddingChart.U W) ⟶ X.toSchPseudofunctor from RelativeConeEmbeddingChart.toSource W)
local notation "tgt(" W ")" => (show ss(RelativeConeEmbeddingChart.P W) ⟶ S.toSchPseudofunctor from RelativeConeEmbeddingChart.toTarget W)

set_option backward.isDefEq.respectTransparency false in
/-- Form the chart morphism from a comparison through an intermediate
centre and ambient scheme, retaining the source cell. -/
theorem coneSpecialization_chartRestriction (W W' : RelativeConeEmbeddingChart p)
    {V D : Scheme.{0}} (u : V ⟶ W.U) (s : D ⟶ W.P)
    (H : ss(W'.U) ⟶ ss(V)) (R : ss(W'.P) ⟶ ss(D))
    (h : W'.U ⟶ W.U) (r : W'.P ⟶ W.P) (comm : W'.i ≫ r = h ≫ W.i)
    (hh : H ≫ sm(u) = sm(h)) (hr : R ≫ sm(s) = sm(r))
    (a : src(W') ≅ H ≫ sm(u) ≫ W.toSource) (b : tgt(W') ≅ R ≫ sm(s) ≫ W.toTarget) :
    let C := whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_comp_eq u W.i))
      W.toTarget ≪≫ α_ sm(u) sm(W.i) tgt(W) ≪≫ whiskerLeftIso sm(u) ov(W) ≪≫
        (α_ sm(u) src(W) p).symm
    let a' := a ≪≫ (α_ H sm(u) src(W)).symm ≪≫ whiskerRightIso (eqToIso hh) src(W)
    (∀ T (m : ss(W'.U).obj T)
      (gap : atP(sm(s),T,atP(R,T,atP(sm(W'.i),T,m))) ⟶ atP(sm(u ≫ W.i),T,atP(H,T,m))),
      ev(ov(W').hom,T,m) = ev(b.hom,T,atP(sm(W'.i),T,m)) ≫ (W.toTarget.app T).toFunctor.map gap ≫
        ev(C.hom,T,atP(H,T,m)) ≫ (p.app T).toFunctor.map (ev(a.inv,T,m))) →
    ∃ sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
        (λ_ p ≪≫ (ρ_ p).symm) W W',
      sq.h = h ∧ sq.r = r ∧ HEq sq.c₁ (ρ_ src(W') ≪≫ a') := by
  intro C a' he
  let b' := b ≪≫ (α_ R sm(s) tgt(W)).symm ≪≫ whiskerRightIso (eqToIso hr) tgt(W)
  have hc := coneSpecialization_chartArm p sm(W.i) sm(W'.i) src(W) src(W') tgt(W) tgt(W')
    ov(W) ov(W') sm(u) sm(s) H R sm(u ≫ W.i) (schemeStackMap_comp_eq u W.i)
    sm(h) hh sm(r) hr a b he
  exact ⟨⟨h,r,comm,ρ_ src(W') ≪≫ a',ρ_ tgt(W') ≪≫ b',
    coneSpecialization_chartPasting W W' h r comm a' b' hc⟩, rfl,rfl,HEq.rfl⟩
end HodgeAtoms.Stack
