module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_shrink
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.basic_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_open
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_span
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_frames
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ambient_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme.api.ofScheme_precomp

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

-- The Module instances on conormal sections and the category of costructured arrows
-- require unfolding the test point definitions.
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously realize two spanning conormal frames by equations
generating the ideals on a common principal neighbourhood, retaining
the marked stack point, relative dimension and terminal comparison. -/
theorem coneSpecialization_shrinkPair {K : Type} [Field K]
    {M B : StackOver (Spec (.of K))} {π : StackOver.Hom M B}
    {F : StackInGroupoids.{0}} {q : F.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor}
    {w : F.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor}
    (hw : IsClosedImmersion w) (W : RelativeConeEmbeddingChart π.left)
    [IsAffine W.U] [IsAffine W.P] [AlgebraicGeometry.IsIntegral W.P]
    (s : W.P ⟶ Spec (.of K)) (hs : W.toTarget.vcomp B.toBase = schemeStackMap s)
    (n : ℕ) (hd : SmoothOfRelativeDimension n s)
    {Z : Scheme.{0}} [IsAffine Z] (t : StackInGroupoids.Hom (schemeStack Z) F)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (j : Z ⟶ W.U) [AlgebraicGeometry.IsClosedImmersion j]
    (hc : AlgebraicGeometry.IsClosedImmersion (j ≫ W.i))
    (ov : Stack.ofPresheafHom (yoneda.map (j ≫ W.i)) ≫ W.toTarget ≅ t ≫ q)
    (k : (map w).obj (schemePointObject t) ⟶ W.point) (hk : k.base = j)
    (term : Nonempty (IsTerminal (CostructuredArrow.mk k)))
    (cart : IsTwoCartesian t (schemeStackMap j) w W.toSource)
    (η : StackPoints F) (x : W.U) (hx : StackPoints.ofScheme W.toSource x = stackPointsMap w η)
    {σ τ : Type} :
    let p : M.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := π.left
    letI := W.isClosedImmersion
    let V : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W.P,W.toTarget,W.smooth,j ≫ W.i,hc,ov⟩
    ∀ (u : σ → Γ(W.i.conormal.obj, ⊤)) (z : τ → Γ((j ≫ W.i).conormal.obj, ⊤))
      (_ : Submodule.span Γ(W.U, ⊤) (Set.range u) = ⊤)
      (_ : Submodule.span Γ(Z, ⊤) (Set.range z) = ⊤)
      (v : σ → Γ(W.i.ker.sheaf, ⊤)) (l : τ → Γ((j ≫ W.i).ker.sheaf, ⊤))
      (_ : ∀ i, u i = Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤
        (W.i.pullbackSections W.i.ker.sheaf ⊤ (v i)))
      (_ : ∀ i, z i = Scheme.Modules.Hom.app (j ≫ W.i).conormalObjIsoPullbackKer.inv ⊤
        ((j ≫ W.i).pullbackSections (j ≫ W.i).ker.sheaf ⊤ (l i))),
    ∃ (W' : RelativeConeEmbeddingChart π.left)
      (a : EmbeddingChartMorphism (g := 𝟙 M.X.toSchPseudofunctor)
        (i := 𝟙 B.X.toSchPseudofunctor) ((λ_ p) ≪≫ (ρ_ p).symm) W W') (x' : W'.U),
      a.h x' = x ∧ StackPoints.ofScheme W'.toSource x' = stackPointsMap w η ∧
      IsAffine W'.U ∧ ∃ (_ : IsAffine W'.P), AlgebraicGeometry.IsIntegral W'.P ∧
      IsOpenImmersion a.h ∧ IsOpenImmersion a.r ∧ IsPullback W'.i a.h a.r W.i ∧
      W'.toTarget.vcomp B.toBase = schemeStackMap (a.r ≫ s) ∧
      SmoothOfRelativeDimension n (a.r ≫ s) ∧
    ∃ (j' : Z ⟶ W'.U) (_ : AlgebraicGeometry.IsClosedImmersion j')
      (hc' : AlgebraicGeometry.IsClosedImmersion (j' ≫ W'.i))
      (s' : (schemeStack W'.P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (hs : IsRepresentableWith (HoldsViaSome @Smooth) s')
      (o : Stack.ofPresheafHom (yoneda.map (j' ≫ W'.i)) ≫ s' ≅ t ≫ q),
      let V' : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W'.P,s',hs,j' ≫ W'.i,hc',o⟩
      ∃ (b : EmbeddingChartMorphism (g := 𝟙 F.toSchPseudofunctor)
        (i := 𝟙 B.X.toSchPseudofunctor) ((λ_ q) ≪≫ (ρ_ q).symm) V V')
        (k' : (map w).obj V'.point ⟶ W'.point),
        b.h = 𝟙 Z ∧ b.r = a.r ∧ s' = schemeStackMap a.r ≫ W.toTarget ∧
        IsPullback V'.i b.h b.r V.i ∧ IsPullback j' b.h a.h j ∧
        k'.base = j' ∧ k' ≫ a.pointMap = (map w).map b.pointMap ≫ k ∧
        Nonempty (IsTerminal (CostructuredArrow.mk k')) ∧
        IsTwoCartesian t (schemeStackMap j') w W'.toSource ∧
          letI := W'.isClosedImmersion
          let α : σ → Γ(W'.P, ⊤) := fun i => a.r.appTop (W.i.ker.sheafι.app ⊤ (v i))
          let β : τ → Γ(W'.P, ⊤) := fun i => a.r.appTop ((j ≫ W.i).ker.sheafι.app ⊤ (l i))
          W'.i.ker.ideal ⟨⊤, isAffineOpen_top W'.P⟩ = Ideal.span (Set.range α) ∧
          (j' ≫ W'.i).ker.ideal ⟨⊤, isAffineOpen_top W'.P⟩ = Ideal.span (Set.range β) ∧
          ∃ (v' : σ → Γ(W'.i.ker.sheaf, ⊤)) (l' : τ → Γ((j' ≫ W'.i).ker.sheaf, ⊤)),
            (∀ i, W'.i.ker.sheafι.app ⊤ (v' i) = α i) ∧
            (∀ i, (j' ≫ W'.i).ker.sheafι.app ⊤ (l' i) = β i) ∧
            (∀ i, a.conormalSection (u i) = Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.inv ⊤
              (W'.i.pullbackSections W'.i.ker.sheaf ⊤ (v' i))) ∧
            (∀ i, b.conormalSection (z i) = Scheme.Modules.Hom.app (j' ≫ W'.i).conormalObjIsoPullbackKer.inv ⊤
              ((j' ≫ W'.i).pullbackSections (j' ≫ W'.i).ker.sheaf ⊤ (l' i))) := by
  let := W.isClosedImmersion
  intro p V u z su sz v l hv hl
  have noeth : IsNoetherianRing Γ(W.P, ⊤) := by
    obtain ⟨alg,_,_,ft,_⟩ := coneSpecialization_ambientRing W.P s n
    exact Algebra.FiniteType.isNoetherianRing K _
  have h₁ := coneSpecialization_conormalSpan W.i v u hv su
  have h₂ := coneSpecialization_conormalSpan (j ≫ W.i) l z hl sz
  obtain ⟨r,one,gen⟩ := coneSpecialization_shrinkFrames W.i j
    (fun i => W.i.ker.sheafι.app ⊤ (v i)) (fun i => (j ≫ W.i).ker.sheafι.app ⊤ (l i)) h₁ h₂
  obtain ⟨mem,opn⟩ := coneSpecialization_shrinkOpen W.i j cart η x hx r one
  obtain ⟨W',a,x',ex,au,ap,ip,oh,orr,pb,fr,fh,htg,dim⟩ :=
    coneSpecialization_basicChart W x s hs n hd r mem
  obtain ⟨inc,unit⟩ := opn a.h a.r fh fr
  obtain ⟨j',cj,cji,s',hs',o,b,k',bh,br,es,pb',pj,ek,km,tk,cart'⟩ :=
    coneSpecialization_commonShrink hw a pb t ht j hc ov k hk term inc
  have := W'.isClosedImmersion
  have ex' : StackPoints.ofScheme W'.toSource x' = stackPointsMap w η := by
    let T : (schemeStack W'.U).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := W'.toSource
    refine (ofScheme_eq_of_iso (X := M.X) (a := T) ((ρ_ T).symm ≪≫ a.c₁) x').trans ?_
    exact (StackPoints.ofScheme_precomp W.toSource a.h x').trans
      ((congrArg (StackPoints.ofScheme W.toSource) ex).trans hx)
  refine ⟨W',a,x',ex,ex',au,ap,ip,oh,orr,pb,htg,dim,j',cj,cji,s',hs',o,b,k',bh,br,es,pb',pj,ek,km,tk,cart',?_⟩
  obtain ⟨g₁,g₂⟩ := gen a.r W'.i j' a.h b.h pb (br ▸ pb') unit
  obtain ⟨v',ev,fv⟩ := coneSpecialization_shrinkLifts a.comm v u hv
  obtain ⟨l',el,fl⟩ := coneSpecialization_shrinkLifts b.comm l z hl
  refine ⟨g₁,g₂,v',l',ev,?_,?_,?_⟩
  · intro i
    exact (el i).trans (congrArg (fun f : W'.P ⟶ W.P => f.appTop ((j ≫ W.i).ker.sheafι.app ⊤ (l i))) br)
  · intro i
    exact (a.conormalSection_def _).trans (fv i)
  · intro i
    exact (b.conormalSection_def _).trans (fl i)
end HodgeAtoms.Stack
