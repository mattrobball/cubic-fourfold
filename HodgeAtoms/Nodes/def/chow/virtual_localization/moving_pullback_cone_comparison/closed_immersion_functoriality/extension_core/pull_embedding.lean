module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pull_embedding_outer

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
/-- Pull a closed embedding chart back along a closed immersion, retaining the ambient
scheme and the terminal arrow induced by the comparison of charts. -/
theorem coneSpecialization_pullEmbeddingCell {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {w : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hw : IsClosedImmersion w) (e : w ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (W : RelativeConeEmbeddingChart p) :
    ∃ (Z : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack Z) F)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
      (i : Z ⟶ W.U) (_ : AlgebraicGeometry.IsClosedImmersion i)
      (hc : AlgebraicGeometry.IsClosedImmersion (i ≫ W.i))
      (ov : (Stack.ofPresheafHom (yoneda.map (i ≫ W.i))) ≫ W.toTarget ≅ t ≫ q),
      let V : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W.P,W.toTarget,W.smooth,i ≫ W.i,hc,ov⟩
      ∃ sq : EmbeddingChartMorphism (g := w) (i := 𝟙 S.toSchPseudofunctor) e W V,
        sq.h = i ∧ sq.r = 𝟙 W.P ∧ IsTwoCartesian t (schemeStackMap i) w W.toSource ∧
        Nonempty (Limits.IsTerminal (CostructuredArrow.mk sq.pointMap)) ∧
        IsTwoCartesianWithCell w W.toSource V.toSource (schemeStackMap sq.h) sq.c₁ := by
  obtain ⟨Z,t,ht,i,hi,hc,ov,sq,hs,hr,cart,hterm,hcell,_⟩ :=
    coneSpecialization_pullEmbeddingOuter hw e W
  exact ⟨Z,t,ht,i,hi,hc,ov,sq,hs,hr,cart,hterm,hcell⟩

/-- Pull a closed embedding chart back along a closed immersion, retaining the ambient
scheme and the terminal arrow induced by the comparison of charts. -/
theorem coneSpecialization_pullEmbedding {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {w : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hw : IsClosedImmersion w) (e : w ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (W : RelativeConeEmbeddingChart p) :
    ∃ (Z : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack Z) F)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
      (i : Z ⟶ W.U) (_ : AlgebraicGeometry.IsClosedImmersion i)
      (hc : AlgebraicGeometry.IsClosedImmersion (i ≫ W.i))
      (ov : (Stack.ofPresheafHom (yoneda.map (i ≫ W.i))) ≫ W.toTarget ≅ t ≫ q),
      let V : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W.P,W.toTarget,W.smooth,i ≫ W.i,hc,ov⟩
      ∃ sq : EmbeddingChartMorphism (g := w) (i := 𝟙 S.toSchPseudofunctor) e W V,
        sq.h = i ∧ sq.r = 𝟙 W.P ∧ IsTwoCartesian t (schemeStackMap i) w W.toSource ∧
        Nonempty (Limits.IsTerminal (CostructuredArrow.mk sq.pointMap)) := by
  obtain ⟨Z,t,ht,i,hi,hc,ov,sq,hs,hr,cart,hterm,-⟩ := coneSpecialization_pullEmbeddingCell hw e W
  exact ⟨Z,t,ht,i,hi,hc,ov,sq,hs,hr,cart,hterm⟩

end HodgeAtoms.Stack
