module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.enriched_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_cut_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- Put the evaluation on all the markings and the evaluation on just
the nodes over the same product. The proper equivalence of the two cuts
preserves the projections and identifies their matching cycles. -/
theorem bigJFixed_enriched_test (Y L U R : SmoothProjectiveComplexVariety)
    {D m l : ℕ} [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension m U.over.hom]
    (a : L.over ⟶ Y.over) (b : R.over ⟶ Y.over) (s : R.over ⟶ U.over)
    [SmoothOfRelativeDimension l a.left] [SmoothOfRelativeDimension m b.left]
    (hr : IsPullback b.left s.left Y.over.hom U.over.hom)
    {X A P M : StackOver S} (hX : IsSeparatedDMFiniteType X) (hA : IsSeparatedDMFiniteType A)
    (hP : IsSeparatedDMFiniteType P) (hM : IsSeparatedDMFiniteType M)
    (prX : dmFiniteTypeProperStacks.IsProperStack X) (prA : dmFiniteTypeProperStacks.IsProperStack A)
    (prP : dmFiniteTypeProperStacks.IsProperStack P)
    (x : Hom P X) (y : Hom P A) (xy : IsTwoCartesian x.left y.left X.toBase A.toBase)
    (f : Hom X (schemeOverStack L.over)) (g : Hom A (schemeOverStack R.over)) :
    let B := Over.mk (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    let d := TopologicalSpace.dim Y.over.left
    ∀ (hY : IsSeparatedDMFiniteType (schemeOverStack Y.over))
      (hB : IsSeparatedDMFiniteType (schemeOverStack B))
      (j : Hom (schemeOverStack Y.over) (schemeOverStack B))
      (_ : j.left = schemeStackMap (pullback.diagonal Y.over.hom))
      (hj : IsStackRegularClosedImmersionOfCodimension d j.left)
      (t : Hom P (schemeOverStack B))
      (_ : ∀ V z, (pt(f,V).obj (pt(x,V).obj z)).down.as ≫ a.left =
        (pt(t,V).obj z).down.as ≫ pullback.fst Y.over.hom Y.over.hom)
      (_ : ∀ V z, (pt(g,V).obj (pt(y,V).obj z)).down.as ≫ b.left =
        (pt(t,V).obj z).down.as ≫ pullback.snd Y.over.hom Y.over.hom),
    let Z := StackOver.twoFibreProduct t j
    let π' := StackOver.twoFibreProductFst t j
    let hZ := twoFibreProduct_dmFiniteType hY hB hP j t
    ∀ (F : Hom Z M) (hF : IsProperMorphismDMStacks hZ hM F),
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let T := Over.mk (pullback.fst L.over.hom R.over.hom ≫ L.over.hom)
    IsPullback (pullback.fst a.left b.left) (pullback.snd a.left b.left ≫ s.left)
      L.over.hom U.over.hom ∧
    AlgebraicGeometry.IsIntegral W.left ∧ IsProjective W.hom ∧
    SmoothOfRelativeDimension (D + m) W.hom ∧
    ∃ (hL : IsSeparatedDMFiniteType (schemeOverStack L.over))
      (hR : IsSeparatedDMFiniteType (schemeOverStack R.over))
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (hW : IsSeparatedDMFiniteType (schemeOverStack W))
      (p : Hom (schemeOverStack T) (schemeOverStack L.over))
      (q : Hom (schemeOverStack T) (schemeOverStack R.over))
      (inc : W.left ⟶ T.left) (ι : Hom (schemeOverStack W) (schemeOverStack T))
      (test : Hom P (schemeOverStack T)),
      p.left = schemeStackMap (pullback.fst L.over.hom R.over.hom) ∧
      q.left = schemeStackMap (pullback.snd L.over.hom R.over.hom) ∧
      IsTwoCartesian p.left q.left (schemeOverStack L.over).toBase (schemeOverStack R.over).toBase ∧
      inc ≫ pullback.fst L.over.hom R.over.hom = pullback.fst a.left b.left ∧
      inc ≫ pullback.snd L.over.hom R.over.hom = pullback.snd a.left b.left ∧
      ι.left = schemeStackMap inc ∧
      ∃ hi : IsStackRegularClosedImmersionOfCodimension d ι.left,
      IsProperMorphismDMStacks hX hL f ∧ IsProperMorphismDMStacks hA hR g ∧
      IsProperMorphismDMStacks hP hT test ∧
      Nonempty ((test.left ≫ p.left : P.X.toSchPseudofunctor ⟶ (schemeStack L.over.left).toSchPseudofunctor) ≅
        x.left ≫ f.left) ∧
      Nonempty ((test.left ≫ q.left : P.X.toSchPseudofunctor ⟶ (schemeStack R.over.left).toSchPseudofunctor) ≅
        y.left ≫ g.left) ∧
      let Q := StackOver.twoFibreProduct test ι
      let π := StackOver.twoFibreProductFst test ι
      let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
      dmFiniteTypeProperStacks.IsProperStack Q ∧
      IsProperMorphismDMStacks hQ hW (StackOver.twoFibreProductSnd test ι) ∧
      ∃ e : Hom Q Z, e.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (e.left.vcomp π'.left) π.left) ∧
        ∃ he : IsProperMorphismDMStacks hQ hZ e,
          ∀ (k n : ℤ) (u : rationalChowGroup X.X k) (v : rationalChowGroup A.X n),
            bigJFixed_matchingCut hX hA hP hW hT hM x y xy ι test d hi
              (cmp e F) (dmStackProperComposition _ _ _ e F he hF) k n u v =
            bigJFixed_matchingCut hX hA hP hY hB hM x y xy j t d hj F hF k n u v := by
  intro B d hY hB j ej hj t hx hy Z π' hZ F hF W T
  have : Smooth a.left :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension (n := l) a.left).mp inferInstance).1
  obtain ⟨hw,hi,hpr,hd,hL,hR,hT,hW,p,q,hp,hq,sq,inc,ι,hl,hr',hι,reg⟩ :=
    bigJFixed_matching_target Y L U R (D := D) (m := m) a b s hr
  let _ : IsProjective W.hom := hpr
  let p₀ : T ⟶ L.over := Over.homMk (pullback.fst _ _) rfl
  let q₀ : T ⟶ R.over := Over.homMk (pullback.snd _ _) pullback.condition.symm
  obtain ⟨test,ep,eq,ptt⟩ := bigJFixed_product_map p q sq p₀ q₀ hp hq (cmp x f) (cmp y g)
  have ht := properDMStack_hom_isProper hP hT prP test
  have prQ := matchedStack_isProper hP hT hW test ht ι
  refine ⟨hw,hi,hpr,hd,hL,hR,hT,hW,p,q,inc,ι,test,hp,hq,sq,hl,hr',hι,reg,
    properDMStack_hom_isProper _ _ prX _, properDMStack_hom_isProper _ _ prA _,
    ht,ep,eq,prQ,properDMStack_hom_isProper _ _ prQ _,?_⟩
  have fst : ∀ V z, (pt(test,V).obj z).down.as ≫ pullback.fst L.over.hom R.over.hom ≫ a.left =
      (pt(t,V).obj z).down.as ≫ pullback.fst Y.over.hom Y.over.hom := by
    intro V z
    erw [← Category.assoc]
    exact (congrArg (· ≫ a.left) (ptt V z).1).trans (hx V z)
  have snd : ∀ V z, (pt(test,V).obj z).down.as ≫ pullback.snd L.over.hom R.over.hom ≫ b.left =
      (pt(t,V).obj z).down.as ≫ pullback.snd Y.over.hom Y.over.hom := by
    intro V z
    erw [← Category.assoc]
    exact (congrArg (· ≫ b.left) (ptt V z).2).trans (hy V z)
  obtain ⟨e,he,cell,pe,hg⟩ := bigJFixed_enriched_cut Y a b (l := l) (m := m) hP inc hl hr'
    test t fst snd hW hT hY hB ι j hι ej d reg hj
  exact ⟨e,he,cell,pe,bigJFixed_matchingCut_comp hX hA hP hW hT hY hB hM x y xy
    ι test j t d reg hj e pe hg F hF⟩

end HodgeAtoms
