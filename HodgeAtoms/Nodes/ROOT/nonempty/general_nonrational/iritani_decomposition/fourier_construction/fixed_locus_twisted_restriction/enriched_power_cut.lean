module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.enriched_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_cap_chow
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public noncomputable section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of ℂ)

variable {C : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
open scoped Bicategory
local notation "Open(" A "," X ";" j ")" => representableOpenImmersion
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X)) (StackInGroupoids.toSchPseudofunctor (StackOver.X A)) j
set_option cleanup.letToHave false

/-- The ordered matching and the enriched evaluation cut have a common
presentation. The evaluation targets retain the arm and centre projections,
and the lifted cycle agrees with the original diagonal class. -/
theorem bigJFixed_enriched_power_cut (F₀ : SmoothProjectiveComplexVariety) {m : ℕ}
    (B : Fin (m+1) → StackOver S) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    (prB : ∀ j, dmFiniteTypeProperStacks.IsProperStack (B j))
    (hC : IsSeparatedDMFiniteType C) (prC : dmFiniteTypeProperStacks.IsProperStack C) :
    let F := F₀.over
    ∀ (centre : Fin (m+1) → Hom C (schemeOverStack F)) (branch : ∀ j, Hom (B j) (schemeOverStack F)),
    let X := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S)
      (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
      (fun j => toBaseHomL (B j.castSucc))
    let proj : ∀ j, Hom X.1 (B j) :=
      Fin.lastCases (motive := fun j => Hom X.1 (B j)) X.2.1 X.2.2
    let r := toBaseHomL X.1
    let v := toBaseHomL C
    let P := StackOver.twoFibreProduct r v
    let x := StackOver.twoFibreProductFst r v
    let y := StackOver.twoFibreProductSnd r v
    let M := bigJFixedOrderedMatching B centre branch
    let Y := schemePower F (m+1)
    let Z₀ : SmoothProjectiveComplexVariety :=
      @SmoothProjectiveComplexVariety.mk Y.left (schemePower_projective_integral F₀ (m+1)).1 Y.hom
        (by
          have := schemePower_smoothOfRelativeDimension F₀.over (TopologicalSpace.dim F₀.over.left) (m+1)
          exact SmoothOfRelativeDimension.smooth ((m+1) * TopologicalSpace.dim F₀.over.left) _)
        (schemePower_projective_integral F₀ (m+1)).2.2.1
    letI : AlgebraicGeometry.IsIntegral Y.left := (schemePower_projective_integral F₀ (m+1)).1
    letI : IsProjective Y.hom := (schemePower_projective_integral F₀ (m+1)).2.2.1
    let B₀ := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    ∀ hM : IsSeparatedDMFiniteType M.1,
    IsSeparatedDMFiniteType X.1 ∧ dmFiniteTypeProperStacks.IsProperStack X.1 ∧
    dmFiniteTypeProperStacks.IsProperStack P ∧
    ∃ xy : IsTwoCartesian x.left y.left X.1.toBase C.toBase,
    SmoothAlgebraicStackOfDimension (schemeOverStack Y) (TopologicalSpace.dim Y.left) ∧
    ∃ (hP : IsSeparatedDMFiniteType P) (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
      (hB₀ : IsSeparatedDMFiniteType (schemeOverStack B₀))
      (j : Hom (schemeOverStack Y) (schemeOverStack B₀)),
      j.left = schemeStackMap (pullback.diagonal Y.hom) ∧
      ∃ reg : IsStackRegularClosedImmersionOfCodimension (TopologicalSpace.dim Y.left) j.left,
    ∃ (c : Hom C (schemeOverStack Y)) (β : Hom X.1 (schemeOverStack Y))
      (t : Hom P (schemeOverStack B₀)),
      (∀ V z k, (pt(c,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
        (pt(centre k,V).obj z).down.as) ∧
      (∀ V z k, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
        (pt(branch k,V).obj (pt(proj k,V).obj z)).down.as) ∧
      (∀ V z, (pt(t,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom =
        (pt(β,V).obj (pt(x,V).obj z)).down.as) ∧
      (∀ V z, (pt(t,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom =
        (pt(c,V).obj (pt(y,V).obj z)).down.as) ∧
      let Z := StackOver.twoFibreProduct t j
      let π' := StackOver.twoFibreProductFst t j
      let hZ := twoFibreProduct_dmFiniteType hY hB₀ hP j t
      dmFiniteTypeProperStacks.IsProperStack Z ∧
      ∃ (link : Hom Z M.1) (hlink : IsProperMorphismDMStacks hZ hM link), link.left.IsFiberwiseEquiv ∧
        (∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ,
          pt(link,V) ⋙ pt(M.2.1,V) = pt(π',V) ⋙ pt(y,V) ∧
          ∀ j, pt(link,V) ⋙ pt(M.2.2 j,V) = pt(π',V) ⋙ pt(x,V) ⋙ pt(proj j,V)) ∧
        Nonempty (@Iso (Z.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (link.left.vcomp M.2.1.left)
          (π'.left.vcomp y.left)) ∧
        (∀ k, Nonempty (@Iso (Z.X.toSchPseudofunctor ⟶ (B k).X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (link.left.vcomp (M.2.2 k).left)
          (π'.left.vcomp (x.left.vcomp (proj k).left)))) ∧
      ∀ (L U R : SmoothProjectiveComplexVariety) (D m₀ l : ℕ)
        [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension m₀ U.over.hom]
        (a : L.over ⟶ Y) (b : R.over ⟶ Y) (s : R.over ⟶ U.over)
        [SmoothOfRelativeDimension l a.left] [SmoothOfRelativeDimension m₀ b.left]
        (_ : IsPullback b.left s.left Y.hom U.over.hom)
        (f : Hom X.1 (schemeOverStack L.over)) (g : Hom C (schemeOverStack R.over))
        (_ : ∀ V z, (pt(f,V).obj z).down.as ≫ a.left = (pt(β,V).obj z).down.as)
        (_ : ∀ V z, (pt(g,V).obj z).down.as ≫ b.left = (pt(c,V).obj z).down.as),
      let hX := bigJFixed_arm_product_proper B hB prB hC prC |>.1
      let d := TopologicalSpace.dim Y.left
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Z₀.over.hom))
    let T := Over.mk (pullback.fst L.over.hom R.over.hom ≫ L.over.hom)
    IsPullback (pullback.fst a.left b.left) (pullback.snd a.left b.left ≫ s.left)
      L.over.hom U.over.hom ∧
    AlgebraicGeometry.IsIntegral W.left ∧ IsProjective W.hom ∧
    SmoothOfRelativeDimension (D + m₀) W.hom ∧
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
      IsProperMorphismDMStacks hX hL f ∧ IsProperMorphismDMStacks hC hR g ∧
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
          (∀ (k n : ℤ) (u : rationalChowGroup X.1.X k) (v : rationalChowGroup C.X n),
            bigJFixed_matchingCut hX hC hP hW hT hM x y xy ι test d hi
              (cmp e link) (dmStackProperComposition _ _ _ e link he hlink) k n u v =
            bigJFixed_matchingCut hX hC hP hY hB₀ hM x y xy j t d reg link hlink k n u v) ∧
    let aQ : Hom Q M.1 := cmp e link
    let haQ := dmStackProperComposition _ _ _ e link he hlink
    ∃ (D : FppfSliceStack S),
    let H := StackOver.ofSlice D.val D.property.1 D.property.2
    ∃ (hH : IsSeparatedDMFiniteType H) (_ : dmFiniteTypeProperStacks.IsProperStack H)
      (a : Hom H Q) (_ : a.left.IsFiberwiseEquiv)
      (b : Hom Q H) (hb : IsProperMorphismDMStacks hQ hH b),
      b.left.IsFiberwiseEquiv ∧
      (∀ {Y : Scheme.{0}} (g : StackInGroupoids.Hom Q.X (schemeStack Y)),
        b.left.vcomp (a.left.vcomp g) = g) ∧
      (∀ {Z A B : StackOver S} (j : Hom Z Q) (v : Hom Q A) (p : Hom Z A) (g : Hom A B),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (j.left.vcomp v.left) p.left) →
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((j.left.vcomp b.left).vcomp (a.left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))) ∧
    let f : Hom H M.1 := cmp a aQ
    f.left.IsFiberwiseEquiv ∧
    ∃ (hp : IsProperMorphismDMStacks hH hM f)
      (hf : IsFlatMorphismDMStacks f.left) (hd : IsPureRelativeDimensionDMStacks f.left 0)
      (ρ : Hom M.1 H) (hρ : IsProperMorphismDMStacks hM hH ρ),
    ρ.left.IsFiberwiseEquiv ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ρ.left.vcomp f.left) (𝟙 (M.1.X.toSchPseudofunctor))) ∧
    ∀ (k n : ℤ) (u : rationalChowGroup X.1.X k) (v : rationalChowGroup C.X n),
    let l := k + n - d
    let V := bigJFixed_matchingCut hX hC hP hW hT hM x y xy ι test d hi aQ haQ k n u v
    let G := refinedGysin hW hT hP ι test d hi (k+n)
      ((bigJFixed_chow_product hX hC hP x y xy k n).exists.choose u v)
    let lift := rationalChowReindex (Int.add_zero l) (rationalChowFlatPullback hH hM f hf 0 hd l V)
    chowProperPushforward ℂ l hQ hH b hb G = lift ∧
    chowProperPushforward ℂ l hM hH ρ hρ V = lift ∧
    chowProperPushforward ℂ l hH hM f hp lift = chowProperPushforward ℂ l hQ hM aQ haQ G ∧
    ∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B) (j : Hom B H) (hj : Open(B,H; j.left)),
      ∃ w : Hom B Q,
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (w.left.vcomp aQ.left) (j.left.vcomp f.left)) ∧
        ∃ hw : Open(B,Q; w.left),
          openChowRestriction hB hH j hj l lift = openChowRestriction hB hQ w hw l G := by
  intro F centre branch X proj r v P x y M Y Z₀
  let : AlgebraicGeometry.IsIntegral Y.left := (schemePower_projective_integral F₀ (m+1)).1
  let : IsProjective Y.hom := (schemePower_projective_integral F₀ (m+1)).2.2.1
  intro B₀ hM
  obtain ⟨hX,prX,prP,xy,smooth,hP,hY,hB₀,j,hj,reg,c,β,t,hc,hβ,hx,hy,prZ,link,hlink,elink,pts,cc,bc⟩ :=
    bigJFixed_power_cut F₀ B hB prB hC prC centre branch hM
  refine ⟨hX,prX,prP,xy,smooth,hP,hY,hB₀,j,hj,reg,c,β,t,hc,hβ,hx,hy,prZ,link,hlink,elink,pts,cc,bc,?_⟩
  intro L U R D m₀ l _ _ a b s _ _ hr f g hf hg hX' d W T
  obtain ⟨pull,irr,projW,smW,hL,hR,hT,hW,p,q,inc,ι,test,hp,hq,cart,hl,hr',hι,hi,pf,pg,ptest,
    ep,eq,prQ,pQ,e,ee,comm,he,cycle⟩ :=
    bigJFixed_enriched_test Z₀ L U R (D := D) (m := m₀) (l := l) a b s hr hX hC hP hM
      prX prC prP x y xy f g hY hB₀ j hj reg t
      (fun V z => (hf V _).trans (hx V z).symm) (fun V z => (hg V _).trans (hy V z).symm) link hlink
  refine ⟨pull,irr,projW,smW,hL,hR,hT,hW,p,q,inc,ι,test,hp,hq,cart,hl,hr',hι,hi,pf,pg,ptest,
    ep,eq,prQ,pQ,e,ee,comm,he,cycle,?_⟩
  exact bigJFixed_cut_slice hX hC hP hW hT hM x y xy ι test d hi (cmp e link)
    (dmStackProperComposition _ _ _ e link he hlink) (ee.comp elink) prQ
end HodgeAtoms
