module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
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
local notation "src(" W ")" => (show ss(RelativeConeEmbeddingChart.U W) ⟶ X.toSchPseudofunctor from RelativeConeEmbeddingChart.toSource W)

set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
open Pseudofunctor.CoGrothendieck
local notation "pt(" W ")" => (ULift.up (Discrete.mk (𝟙 W)))

/-- Transport the factorization of a chart point along equality of scheme maps. -/
theorem coneSpecialization_pointFactor {W U : Scheme.{0}} (R : ss(U) ⟶ X.toSchPseudofunctor)
    {T : ss(W) ⟶ X.toSchPseudofunctor} {L K : ss(W) ⟶ ss(U)}
    (d : T ≅ L ≫ R) (a : L = K) (c : T ≅ K ≫ R)
    (hc : c = d ≪≫ whiskerRightIso (eqToIso a) R)
    (m : (⟨W,atP(T,⟨op W⟩,pt(W))⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨U,atP(R,⟨op U⟩,pt(U))⟩)
    (h : ∃ b : (map K).obj ⟨W,pt(W)⟩ ⟶ ⟨U,pt(U)⟩,
      m = (ι X.toSchPseudofunctor W).map ev(c.hom,⟨op W⟩,pt(W)) ≫ (map R).map b) :
    ∃ b : (map L).obj ⟨W,pt(W)⟩ ⟶ ⟨U,pt(U)⟩,
      m = (ι X.toSchPseudofunctor W).map ev(d.hom,⟨op W⟩,pt(W)) ≫ (map R).map b := by
  subst K
  subst c
  simpa using h

seal HodgeAtoms.schemeStackMap in
/-- The two point maps on the common chart factor using exactly the original
comparison on the second arm. -/
theorem coneSpecialization_pairPointMap (W₁ W₂ : RelativeConeEmbeddingChart p)
    {V W B : Scheme.{0}} (p₁ : V ⟶ W₁.U) (p₂ : V ⟶ W₂.U)
    (cV : sm(p₂) ≫ W₂.toSource ≅ sm(p₁) ≫ W₁.toSource)
    (H : ss(W) ⟶ ss(V))
    {tgt : ss(B) ⟶ S.toSchPseudofunctor} {j : W ⟶ B} [cj : IsClosedImmersion j] :
    let src := H ≫ sm(p₁) ≫ W₁.toSource
    ∀ {et : IsRepresentableWith (HoldsViaSome @Etale) src}
      {sh : IsRepresentableWith (HoldsViaSome @Smooth) tgt}
      {cell : (ofPresheafHom (yoneda.map j) : ss(W) ⟶ ss(B)) ≫ tgt ≅ src ≫ p},
      let W' : RelativeConeEmbeddingChart p := ⟨W,src,et,B,tgt,sh,j,cj,cell⟩
      let e₀ := λ_ p ≪≫ (ρ_ p).symm
      ∀ (f₁ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₁ W')
        (f₂ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₂ W')
        {k₁ : W ⟶ W₁.U} {k₂ : W ⟶ W₂.U}
        (a₁ : H ≫ sm(p₁) = sm(k₁)) (a₂ : H ≫ sm(p₂) = sm(k₂)),
      f₁.h = k₁ → f₂.h = k₂ →
      HEq f₁.c₁ (ρ_ src ≪≫ (Iso.refl src ≪≫ (α_ H sm(p₁) src(W₁)).symm ≪≫
        whiskerRightIso (eqToIso a₁) src(W₁))) →
      HEq f₂.c₁ (ρ_ src ≪≫ (whiskerLeftIso H cV.symm ≪≫ (α_ H sm(p₂) src(W₂)).symm ≪≫
        whiskerRightIso (eqToIso a₂) src(W₂))) →
      let z : ss(V).CoGrothendieck := ⟨W,atP(H,⟨op W⟩,pt(W))⟩
      ∃ b₁ : (map sm(p₁)).obj z ⟶ ⟨W₁.U,pt(W₁.U)⟩,
      ∃ b₂ : (map sm(p₂)).obj z ⟶ ⟨W₂.U,pt(W₂.U)⟩,
      f₁.pointMap = (map W₁.toSource).map b₁ ∧
      f₂.pointMap = (ι X.toSchPseudofunctor W).map ev(cV.inv,⟨op W⟩,z.fiber) ≫
        (map W₂.toSource).map b₂ := by
  intro src et sh cell W' e₀ f₁ f₂ k₁ k₂ a₁ a₂ h₁ h₂ c₁ c₂ z
  subst k₁ k₂
  obtain ⟨b₁,hb₁⟩ := coneSpecialization_pointFactor (W := W) src(W₁)
    (ρ_ src ≪≫ Iso.refl src ≪≫ (α_ H sm(p₁) src(W₁)).symm) a₁ f₁.c₁
    (by rw [eq_of_heq c₁]; simp only [Iso.trans_assoc]) f₁.pointMap f₁.pointMap_as_pair
  obtain ⟨b₂,hb₂⟩ := coneSpecialization_pointFactor (W := W) src(W₂)
    (ρ_ src ≪≫ whiskerLeftIso H cV.symm ≪≫ (α_ H sm(p₂) src(W₂)).symm) a₂ f₂.c₁
    (by rw [eq_of_heq c₂]; simp only [Iso.trans_assoc]) f₂.pointMap f₂.pointMap_as_pair
  refine ⟨b₁,b₂,?_,?_⟩
  · change f₁.pointMap = (ι X.toSchPseudofunctor W).map
      (𝟙 atP(src,⟨op W⟩,pt(W)) ≫ 𝟙 _ ≫ 𝟙 _) ≫ (map W₁.toSource).map b₁ at hb₁
    rw [Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id] at hb₁
    exact hb₁.trans (Category.id_comp ((map W₁.toSource).map b₁))
  · change f₂.pointMap = (ι X.toSchPseudofunctor W).map
      (𝟙 _ ≫ ev(cV.inv,⟨op W⟩,z.fiber) ≫ 𝟙 _) ≫ (map W₂.toSource).map b₂ at hb₂
    simp only [Category.id_comp, Category.comp_id] at hb₂
    exact hb₂

end HodgeAtoms.Stack
