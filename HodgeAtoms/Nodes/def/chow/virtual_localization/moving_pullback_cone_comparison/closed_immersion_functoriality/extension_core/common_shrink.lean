module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.inner_shrink
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.terminal_shrink
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Restrict nested charts along an open chart square containing the
whole inner centre, preserving the terminal point and both pullbacks. -/
theorem coneSpecialization_commonShrink {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {w : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hw : IsClosedImmersion w)
    {W W' : RelativeConeEmbeddingChart p}
    (a : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor)
      (i := 𝟙 S.toSchPseudofunctor) ((λ_ p) ≪≫ (ρ_ p).symm) W W')
    [IsOpenImmersion a.h] [IsOpenImmersion a.r] (pb : IsPullback W'.i a.h a.r W.i)
    {Z : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack Z) F)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (j : Z ⟶ W.U) [AlgebraicGeometry.IsClosedImmersion j]
    (hc : AlgebraicGeometry.IsClosedImmersion (j ≫ W.i))
    (ov : Stack.ofPresheafHom (yoneda.map (j ≫ W.i)) ≫ W.toTarget ≅ t ≫ q)
    (k : (map w).obj (schemePointObject t) ⟶ W.point) (hk : k.base = j)
    (term : Nonempty (IsTerminal (CostructuredArrow.mk k)))
    (inc : Set.range j ⊆ Set.range a.h) :
    let V : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W.P,W.toTarget,W.smooth,j ≫ W.i,hc,ov⟩
    ∃ (j' : Z ⟶ W'.U) (_ : AlgebraicGeometry.IsClosedImmersion j')
      (hc' : AlgebraicGeometry.IsClosedImmersion (j' ≫ W'.i))
      (s : (schemeStack W'.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      (hs : IsRepresentableWith (HoldsViaSome @Smooth) s)
      (o : Stack.ofPresheafHom (yoneda.map (j' ≫ W'.i)) ≫ s ≅ t ≫ q),
      let V' : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W'.P,s,hs,j' ≫ W'.i,hc',o⟩
      ∃ (b : EmbeddingChartMorphism (g := 𝟙 F.toSchPseudofunctor)
        (i := 𝟙 S.toSchPseudofunctor) ((λ_ q) ≪≫ (ρ_ q).symm) V V')
        (k' : (map w).obj V'.point ⟶ W'.point),
        b.h = 𝟙 Z ∧ b.r = a.r ∧ s = schemeStackMap a.r ≫ W.toTarget ∧
        IsPullback V'.i b.h b.r V.i ∧ IsPullback j' b.h a.h j ∧
        k'.base = j' ∧ k' ≫ a.pointMap = (map w).map b.pointMap ≫ k ∧
        Nonempty (IsTerminal (CostructuredArrow.mk k')) ∧
        IsTwoCartesian t (schemeStackMap j') w W'.toSource := by
  intro V
  let j' := IsOpenImmersion.lift a.h j inc
  have hj : j' ≫ a.h = j := IsOpenImmersion.lift_fac _ _ _
  have pj : IsPullback j' (𝟙 Z) a.h j := by
    refine ⟨⟨hj.trans (Category.id_comp j).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => c.snd) ?_ ?_ ?_⟩⟩
    · intro c
      apply (cancel_mono a.h).mp
      rw [Category.assoc,hj,c.condition]
    · intro c; exact Category.comp_id _
    · intro c m _ h; exact (Category.comp_id m).symm.trans h
  have pl : IsPullback (j' ≫ W'.i) (𝟙 Z) a.r (j ≫ W.i) := pj.paste_horiz pb
  have hj' := MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion) pj.flip inferInstance
  have hc' := MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion) pl.flip hc
  obtain ⟨s,hs,o,b,bh,br,se⟩ := coneSpecialization_innerShrink V a.r (j' ≫ W'.i) hc'
    (pl.w.trans (Category.id_comp _))
  have hb : b.pointMap.base = 𝟙 Z := b.pointMap_base.trans bh
  let d := (map w).map b.pointMap ≫ k
  have hd : d.base = j := by
    change b.pointMap.base ≫ k.base = j
    rw [hb,hk]; exact Category.id_comp j
  have md : Mono (show Z ⟶ W.U from d.base) := by rw [hd]; exact inferInstanceAs (Mono j)
  have td := @terminal_arrow_of_base_eq _ _ w _ _ _ k term d (Iso.refl Z)
    (hk.trans ((Category.id_comp _).trans hd).symm) md
  have ma : Mono a.pointMap.base := by rw [a.pointMap_base]; exact inferInstanceAs (Mono a.h)
  obtain ⟨k',ke,km,tk⟩ := coneSpecialization_terminalShrink d td a.pointMap j'
    (by rw [a.pointMap_base]; exact hj.trans hd.symm)
  refine ⟨j',hj',hc',s,hs,o,b,k',bh,br,se,?_,?_,ke,km,tk,?_⟩
  · rw [bh,br]; exact pl
  · rw [bh]; exact pj
  · rw [← ke]
    exact isTwoCartesian_of_terminal_arrow hw W'.toSource t k' tk
end HodgeAtoms.Stack
