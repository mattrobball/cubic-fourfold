module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_point
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_morphism
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pointed_refinement
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.marked_centre
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.marked_pull

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

set_option backward.isDefEq.respectTransparency false in
/-- Refine a marked pair of embeddings to a common affine embedding. The first ambient
map is étale and Cartesian on the centre, and both chart morphisms recover the prescribed
arrows at a single point over an extension of the field. -/
theorem coneSpecialization_commonEmbedding {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (W₁ W₂ : RelativeConeEmbeddingChart p) [IsAffine W₁.P]
    {K : Type} [Field K] (o : X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (g : (⟨Spec (.of K), o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ W₁.point)
    (f : (⟨Spec (.of K), o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ W₂.point) :
    let e₀ := λ_ p ≪≫ (ρ_ p).symm
    ∃ (W' : RelativeConeEmbeddingChart p)
      (f₁ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₁ W')
      (f₂ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₂ W'),
      IsAffine W'.P ∧ Etale f₁.r ∧ Etale f₁.h ∧ Etale f₂.h ∧ IsPullback W'.i f₁.h f₁.r W₁.i ∧
      ∃ (K' : Type) (_ : Field K') (v : X.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩)
        (d : (⟨Spec (.of K'), v⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec (.of K), o⟩)
        (n : (⟨Spec (.of K'), v⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ W'.point),
        d ≫ g = n ≫ f₁.pointMap ∧ d ≫ f = n ≫ f₂.pointMap := by
  intro e₀
  let _ := W₁.isClosedImmersion
  obtain ⟨V, p₁, ep₁, p₂, ep₂, cV, T, π, l, eπ, sur, a, b, δ, hδ, _, _, hf, hg⟩ :=
    coneSpecialization_markedCentre W₂.toSource W₁.toSource W₂.etale W₁.etale o f g
  obtain ⟨x, -⟩ := sur.surj (Classical.arbitrary (Spec (.of K)))
  let m := T.fromSpecResidueField x
  obtain ⟨e, go⟩ := coneSpecialization_pairMorphism W₁ W₂ p₁ p₂ cV
  obtain ⟨D, h, sh, s, cD, Y, q, eq, w, es, eh, iso, B, W, j, cj, u, ou, t, et, pb, ht,
      K', fld, r, y, hy⟩ :=
    coneSpecialization_pointedRefinement W₂.toTarget W₁.toTarget W₂.smooth W₁.i W₂.i p₁ p₂ e (m ≫ l)
  obtain ⟨esrc, stgt, cell, f₁, f₂, a₁, a₂, h₁, h₂, r₁, r₂, c₁, c₂⟩ :=
    go h s cD q w es eh iso j u t ht
  let H := sm(u) ≫ sm(q)
  obtain ⟨b₁, b₂, hb₁, hb₂⟩ := coneSpecialization_pairPointMap W₁ W₂ p₁ p₂ cV H
    f₁ f₂ a₁ a₂ h₁ h₂ c₁ c₂
  let z : (schemeStack V).toSchPseudofunctor.CoGrothendieck := ⟨T, ⟨⟨l⟩⟩⟩
  let z' : (schemeStack V).toSchPseudofunctor.CoGrothendieck :=
    ⟨W, (H.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩⟩
  have hpoint : y ≫ z'.fiber.down.as = (r ≫ m) ≫ z.fiber.down.as := by
    change y ≫ (𝟙 W ≫ u) ≫ q = (r ≫ m) ≫ l
    rw [Category.id_comp, Category.assoc r, hy]
  obtain ⟨v, d, n, _, _, df, dg⟩ := coneSpecialization_markedPull
    W₂.toSource W₁.toSource (schemeStackMap p₂) (schemeStackMap p₁) cV
    (z := z) (w := z') a b b₂ b₁ δ f g (r ≫ m) y hpoint hf hg
  refine ⟨_, f₁, f₂, inferInstanceAs (IsAffine (Spec B)), ?_, ?_, ?_, ?_, K', fld, v, d, n, ?_, ?_⟩
  · rw [r₁]; exact et
  · rw [h₁]; infer_instance
  · rw [h₂]; infer_instance
  · rw [h₁, r₁]; exact pb
  · exact dg.trans (congrArg (n ≫ ·) hb₁.symm)
  · exact df.trans (congrArg (n ≫ ·) hb₂.symm)

end HodgeAtoms.Stack
