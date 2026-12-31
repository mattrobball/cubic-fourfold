module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_chart
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_restriction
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
open TauCeti.Stack (twoFiberProduct)

set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

seal HodgeAtoms.schemeStackMap in
/-- On a common affine refinement of two centres the lifted point gives
a chart mapping to both original embedding charts. The two maps on the
source use precisely the given identification over the centre. -/
theorem coneSpecialization_pairMorphism (W₁ W₂ : RelativeConeEmbeddingChart p)
    {V : Scheme.{0}} (p₁ : V ⟶ W₁.U) [Etale p₁] (p₂ : V ⟶ W₂.U)
    (cV : sm(p₂) ≫ W₂.toSource ≅ sm(p₁) ≫ W₁.toSource) :
    let L := tgt(W₂)
    let A := tgt(W₁)
    let x := p₂ ≫ W₂.i
    let y := p₁ ≫ W₁.i
    ∃ e : (L.app ⟨op V⟩).toFunctor.obj (schemePt x) ≅ (A.app ⟨op V⟩).toFunctor.obj (schemePt y),
    let z : (twoFiberProduct.{1,0} L A).obj ⟨op V⟩ := ⟨schemePt x,schemePt y,e⟩
    ∀ {D : Scheme.{0}} (h : D ⟶ W₁.P) (s : D ⟶ W₂.P) (cD : sm(s) ≫ L ≅ sm(h) ≫ A)
      {Y : Scheme.{0}} (q : Y ⟶ V) [Etale q] (w : Y ⟶ D),
      w ≫ s = q ≫ x → w ≫ h = q ≫ y →
      Nonempty ((twoFiberProduct.map.{1,0} L A q.op).obj z ≅
        ((twoFiberProduct.lift.{1,0} L A sm(s) sm(h) cD).app ⟨op Y⟩).toFunctor.obj (schemePt w)) →
    ∀ {B W : Scheme.{0}} (j : W ⟶ B) [cj : IsClosedImmersion j] (u : W ⟶ Y) [Etale u]
      (t : B ⟶ D) [Etale (t ≫ h)], j ≫ t = u ≫ w →
    let H := sm(u) ≫ sm(q)
    let ξ := sm(p₂) ≫ W₂.toSource
    let η := sm(p₁) ≫ W₁.toSource
    let src := H ≫ η
    let tgt := sm(t) ≫ sm(h) ≫ A
    ∃ (et : IsRepresentableWith (HoldsViaSome @Etale) src)
      (sh : IsRepresentableWith (HoldsViaSome @Smooth) tgt)
      (cell : (ofPresheafHom (yoneda.map j) : ss(W) ⟶ ss(B)) ≫ tgt ≅ src ≫ p),
      let W' : RelativeConeEmbeddingChart p := ⟨W,src,et,B,tgt,sh,j,cj,cell⟩
      let e₀ := λ_ p ≪≫ (ρ_ p).symm
      ∃ (f₁ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₁ W')
        (f₂ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₂ W')
        (a₁ : H ≫ sm(p₁) = sm(u ≫ q ≫ p₁)) (a₂ : H ≫ sm(p₂) = sm(u ≫ q ≫ p₂)),
      f₁.h = u ≫ q ≫ p₁ ∧ f₂.h = u ≫ q ≫ p₂ ∧ f₁.r = t ≫ h ∧ f₂.r = t ≫ s ∧
      HEq f₁.c₁ (ρ_ src ≪≫ (Iso.refl src ≪≫ (α_ H sm(p₁) src(W₁)).symm ≪≫
        whiskerRightIso (eqToIso a₁) src(W₁))) ∧
      HEq f₂.c₁ (ρ_ src ≪≫ (whiskerLeftIso H cV.symm ≪≫ (α_ H sm(p₂) src(W₂)).symm ≪≫
        whiskerRightIso (eqToIso a₂) src(W₂))) := by
  intro L A x y
  let C₁ : sm(y) ≫ A ≅ (sm(p₁) ≫ W₁.toSource) ≫ p :=
    whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_comp_eq p₁ W₁.i)) A ≪≫
      α_ sm(p₁) sm(W₁.i) A ≪≫ whiskerLeftIso sm(p₁) ov(W₁) ≪≫ (α_ sm(p₁) src(W₁) p).symm
  let C₂ : sm(x) ≫ L ≅ (sm(p₂) ≫ W₂.toSource) ≫ p :=
    whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_comp_eq p₂ W₂.i)) L ≪≫
      α_ sm(p₂) sm(W₂.i) L ≪≫ whiskerLeftIso sm(p₂) ov(W₂) ≪≫ (α_ sm(p₂) src(W₂) p).symm
  obtain ⟨e,he⟩ := coneSpecialization_pairChart (X := X) (S := S) (p := p) L A x y
    (sm(p₂) ≫ W₂.toSource) (sm(p₁) ≫ W₁.toSource) cV C₂ C₁
  refine ⟨e,?_⟩
  intro z D h s cD Y q eq w es eh hi B W j cj u eu t et ht H ξ η src tgt
  have hu : H = sm(u ≫ q) := (schemeStackMap_comp_eq u q).symm
  have left (Z : Scheme.{0}) (f : V ⟶ Z) : H ≫ sm(f) = sm(u ≫ q ≫ f) := by
    rw [hu, ← Category.assoc, schemeStackMap_comp_eq (u ≫ q) f]
    rfl
  have right (Z : Scheme.{0}) (f : D ⟶ Z) : sm(t) ≫ sm(f) = sm(t ≫ f) :=
    (schemeStackMap_comp_eq t f).symm
  obtain ⟨o,ho₁,ho₂⟩ := he h s cD q w es eh hi j u t ht
  have htgt : IsRepresentableWith (HoldsViaSome @Smooth) tgt := by
    change IsRepresentableWith _ ((schemeStackMap t).vcomp ((schemeStackMap h).vcomp A))
    rw [← strongTrans_vcomp_assoc, ← schemeStackMap_comp_eq]
    exact compositionRepresentableEtaleSmooth _ _ (schemeStackMap_representableEtale _) W₁.smooth
  have hsrc : IsRepresentableWith (HoldsViaSome @Etale) src :=
    compositionRepresentableEtale _ _
      (compositionRepresentableEtale _ _ (schemeStackMap_representableEtale u) (schemeStackMap_representableEtale q))
      (compositionRepresentableEtale _ _ (schemeStackMap_representableEtale p₁) W₁.etale)
  let cell := (whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_def j)) tgt).symm ≪≫ o
  refine ⟨hsrc,htgt,cell,?_⟩
  intro W' e₀
  have hov : ov(W') = o := by
    change (whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_def j)) tgt) ≪≫ cell = o
    unfold cell
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have comm₁ : j ≫ t ≫ h = (u ≫ q ≫ p₁) ≫ W₁.i := by
    rw [← Category.assoc, ht, Category.assoc, eh]; simp [y]
  have comm₂ : j ≫ t ≫ s = (u ≫ q ≫ p₂) ≫ W₂.i := by
    rw [← Category.assoc, ht, Category.assoc, es]; simp [x]
  obtain ⟨f₁,h₁,r₁,c₁⟩ := coneSpecialization_chartRestriction W₁ W' p₁ h H sm(t) (u ≫ q ≫ p₁) (t ≫ h) comm₁
    (left _ p₁) (right _ h) (Iso.refl src) (Iso.refl tgt) (by rw [hov]; exact ho₁)
  obtain ⟨f₂,h₂,r₂,c₂⟩ := coneSpecialization_chartRestriction W₂ W' p₂ s H sm(t) (u ≫ q ≫ p₂) (t ≫ s) comm₂
    (left _ p₂) (right _ s) (whiskerLeftIso H cV.symm) (whiskerLeftIso sm(t) cD.symm)
    (by rw [hov]; exact ho₂)
  exact ⟨f₁,f₂,left _ p₁,left _ p₂,h₁,h₂,r₁,r₂,c₁,c₂⟩
end HodgeAtoms.Stack
