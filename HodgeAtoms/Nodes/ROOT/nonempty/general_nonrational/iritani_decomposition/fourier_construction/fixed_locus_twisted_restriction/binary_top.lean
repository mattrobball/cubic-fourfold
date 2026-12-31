module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_binary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_model
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)


attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
set_option cleanup.letToHave false
local notation "Open(" A "," X ";" j ")" => representableOpenImmersion
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X)) (StackInGroupoids.toSchPseudofunctor (StackOver.X A)) j
/-- Isomorphic maps of stacks, after forgetting the base. -/
local notation "Two(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X A) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X B))
  Pseudofunctor.StrongTrans.homCategory f g)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _

/-- Two stacks equivalent to `W` carrying classes with the same image on `W`,
and an open part of each that agree over `W`: the two classes restrict to the
same class on the open part. -/
theorem bigJFixed_open_given {X W Q B : StackOver S₀}
    (hX : IsSeparatedDMFiniteType X) (hW : IsSeparatedDMFiniteType W)
    (hQ : IsSeparatedDMFiniteType Q) (hB : IsSeparatedDMFiniteType B)
    (e : StackOver.Hom X W) (f : StackOver.Hom Q W)
    (ee : e.left.IsFiberwiseEquiv) (ef : f.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hW e) (hf : IsProperMorphismDMStacks hQ hW f)
    (j : StackOver.Hom B X) (hj : Open(B,X; j.left))
    (w : StackOver.Hom B Q) (cell : Two(B,W; w.left ≫ f.left, j.left ≫ e.left))
    (hw : Open(B,Q; w.left))
    (k : ℤ) (a : rationalChowGroup X.X k) (b : rationalChowGroup Q.X k)
    (h : chowProperPushforward ℂ k hX hW e hp a = chowProperPushforward ℂ k hQ hW f hf b) :
    openChowRestriction hB hX j hj k a = openChowRestriction hB hQ w hw k b := by
  let t : StackOver.Hom B W := cmp j e
  let s : StackOver.Hom B W := cmp w f
  have oe := bigJFixed_equiv_open e ee
  have of := bigJFixed_equiv_open f ef
  have ht : Open(B,W; t.left) :=
    representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right j.left hj e.left ee
  have hs : Open(B,W; s.left) :=
    representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right w.left hw f.left ef
  have c : Two(B,W; t.left, s.left) := ⟨cell.some.symm⟩
  rw [← bigJFixed_restrict_push hX hW e ee hp oe k a, ← bigJFixed_restrict_push hQ hW f ef hf of k b, h,
    openChowRestriction_comp hB hX hW j e t rfl hj oe ht,
    openChowRestriction_comp hB hQ hW w f s rfl hw of hs]
  exact bigJFixed_open_iso hB hW t s c ht hs k _

set_option cleanup.letToHave false
/-- The class on a slice model of an ordered matching, restricted to an open
part with a split étale map to a fixed component, is the pullback of the
fixed virtual class. The class is the last diagonal cut of a product class
that is a virtual class over a smooth base. -/
theorem bigJFixed_binary_top

    {X W B P D : StackOver S₀} {t : ℤ} {t₁' t₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hW : IsSeparatedDMFiniteType W)
    (hB : IsSeparatedDMFiniteType B)
    (e : StackOver.Hom X W) (ee : e.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hW e)
    (j : StackOver.Hom B X) (hj : Open(B,X; j.left))
    {κ : ℤ} (A : rationalChowGroup X.X κ)
    (hP : IsSeparatedDMFiniteType P) (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (J : BehrendFantechiConeWitness hP hD k G t₁' t₀)
    {a : ℤ} (V : rationalChowGroup P.X a)
    (degree : a = t + (t₀ : ℤ) - t₁')
    (product : rationalChowReindex (X := P.X) degree.symm
      (behrendFantechiVirtualClass hP hD k G J) = V) :
    ∀ {Z : Over (Spec (CommRingCat.of ℂ))} {δ : ℕ}
      (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
      (hT : IsSeparatedDMFiniteType (schemeOverStack sq(Z)))
      (_smooth : SmoothAlgebraicStackOfDimension (schemeOverStack Z) δ)
      (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
      (test : StackOver.Hom P (schemeOverStack sq(Z)))
      (diag : StackOver.Hom (schemeOverStack Z) (schemeOverStack sq(Z)))
      (_ : diag.left = schemeStackMap (pullback.lift (𝟙 Z.left) (𝟙 Z.left) rfl))
      (reg : IsStackRegularClosedImmersionOfCodimension δ diag.left),
    let Q₀ := StackOver.twoFibreProduct test diag
    let hQ₀ : IsSeparatedDMFiniteType Q₀ := twoFibreProduct_dmFiniteType hZ hT hP diag test
    ∀ (f : StackOver.Hom Q₀ W) (_ : f.left.IsFiberwiseEquiv)
      (hfp : IsProperMorphismDMStacks hQ₀ hW f) (hκ : κ = a - δ)
      (_model : chowProperPushforward ℂ (a - δ) hX hW e hp (rationalChowReindex hκ A) =
        chowProperPushforward ℂ (a - δ) hQ₀ hW f hfp (refinedGysin hZ hT hP diag test δ reg a V))
      (w : StackOver.Hom B Q₀) (_cell : Two(B,W; w.left ≫ f.left, j.left ≫ e.left))
      (_ho : Open(B,Q₀; w.left)),
    let g : StackInGroupoids.Hom B.X P.X := w.left.vcomp (StackOver.twoFibreProductFst test diag).left
    let u : StackInGroupoids.Hom B.X (schemeStack Z.left) := w.left.vcomp (StackOver.twoFibreProductSnd test diag).left
    let z : StackInGroupoids.Hom (schemeStack Z.left) (schemeStack (Spec (CommRingCat.of ℂ))) :=
      schemeStackMap Z.hom
    let t₁ : StackInGroupoids.Hom P.X (schemeStack Z.left) :=
      test.left.vcomp (schemeStackMap (pullback.fst Z.hom Z.hom))
    let t₂ : StackInGroupoids.Hom P.X (schemeStack Z.left) :=
      test.left.vcomp (schemeStackMap (pullback.snd Z.hom Z.hom))
    ∀ (q : StackOver.Hom B D)
      (_ : q.left = g.vcomp k.left)
      {M : DerivedCategory (DifferentialStackModules B.X)}
      (P₀ : RelativeDmCotangentPresentation q.left)
      (ψ₀ : M ⟶ P₀.cotangentObject hB.1 hD.1)
      (_hiso : IsIso ((homologyFunctor _ 0).map ψ₀))
      (_hepi : Epi ((homologyFunctor _ (-1)).map ψ₀))
      (ε₁ : Cell(B.X, schemeStack Z.left; g.vcomp t₁, u))
      (ε₂ : Cell(B.X, schemeStack Z.left; g.vcomp t₂, u))
      (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp z, k.left.vcomp D.toBase))
      (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp z, k.left.vcomp D.toBase))
      (pres : RelativeDmCotangentPresentation z) (Ω : Mod[schemeStack Z.left])
      (_ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Z.left).toSchPseudofunctor)) Ω)
      (_hc : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison B.X).inv).obj (dmModulePullbackObj (SDM Z.left) hB.1 u Ω)) δ)
      (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
      (tri : CoincidenceTriangle hB.1 hS G M t₁ t₂ z D.toBase
        g u ε₁ ε₂ d₁ d₂ pres φ)
      (_ : ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z, q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hB.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ ψ₀ =
          (dmStackDerivedPullback u (SDM Z.left) hB.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
              P₀).val)
      (_ξ : GeometricPoint B.X) (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
      (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
      {m₁ m₀ : ℕ}
      (E₀ : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
      (_HE : BehrendFantechiConeWitness hB hpt p E₀ m₁ m₀)
      (T : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
        q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ E₀.presentation))
      {α₀ : DerivedCategory.Q.obj E₀.resolution ⟶ M}
      {δ₀ : T.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj E₀.resolution)⟦(1 : ℤ)⟧}
      (_src : Triangle.mk α₀ (ψ₀ ≫ T.transitivity) δ₀ ∈ distTriang _)
      {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
      (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
      (N : Type) [Fintype N] {V₀ : Scheme.{0}} (v₀ : StackInGroupoids.Hom (schemeStack V₀) Z₀.X)
      (_hv : IsRepresentableWith (HoldsViaSome @Etale) v₀)
      (_hs : IsRepresentableWith (HoldsViaSome @Surjective) v₀)
      (rep : SpaceRep f₀.left v₀)
      (_split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : N => 𝟙 V₀)) ≅ Over.mk rep.toBase))
      (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
        p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
      (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
      (HF : BehrendFantechiConeWitness hZ₀ hpt p₀ F₀ m₁ m₀)
      (_comp : F₀.IsBaseChangeCompatible E₀ f₀.left (𝟙 (schemeStack S₀)) e₀)
      (flat : IsFlatMorphismDMStacks f₀.left) (pure : IsPureRelativeDimensionDMStacks f₀.left 0),
      let dim := 0 + (m₀ : ℤ) - m₁
      ∃ hk : κ = dim,
        rationalChowReindex (X := B.X) hk (openChowRestriction hB hX j hj κ A) =
          rationalChowReindex (X := B.X) (Int.add_zero dim)
            (rationalChowFlatPullback hB hZ₀ f₀ flat 0 pure dim (behrendFantechiVirtualClass hZ₀ hpt p₀ F₀ HF)) := by
  intro Z δ hZ hT smooth hS test diag hdiag reg Q₀ hQ₀ f ef hfp hκ model w cell ho g u' z t₁ t₂
    q hq M P₀ ψ₀ hiso hepi ε₁ ε₂ d₁ d₂ pres Ω hΩ hc φ tri node ξ hpt p hf m₁ m₀ E₀ HE T α₀ δ₀ src
    Z₀ hZ₀ p₀ f₀ N _ V₀ v₀ hv hs rep split e₀ F₀ HF comp flat pure dim
  have restr := bigJFixed_open_given hX hW hQ₀ hB e f ee ef hp hfp j hj w cell ho (a - δ)
    (rationalChowReindex hκ A) (refinedGysin hZ hT hP diag test δ reg a V) model
  refine (bigJFixed_open_binary hP hD k G J V degree product hZ hT smooth hS test diag hdiag reg
    hB w ho q hq P₀ ψ₀ hiso hepi ε₁ ε₂ d₁ d₂ pres Ω hΩ hc φ tri node ξ hpt p hf E₀ HE T src
    hZ₀ p₀ f₀ N v₀ hv hs rep split e₀ F₀ HF comp flat pure).elim fun hk eq => ⟨hκ.trans hk, ?_⟩
  exact ((rationalChowReindex_trans_apply hκ hk _).symm.trans
    (congrArg (fun y => rationalChowReindex (X := B.X) hk y)
      ((openChowRestriction_reindex hB hX j hj hκ A).symm.trans restr))).trans eq

/-- The case of no cut. The class on a slice model restricts on the open
part to a virtual class over a smooth base, and that class is the pullback
of the fixed virtual class along the split étale map. -/
theorem bigJFixed_binary_top_zero
    {X B C : StackOver S₀} {c : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (j : StackOver.Hom B X) (hj : Open(B,X; j.left))
    {κ : ℤ} (A : rationalChowGroup X.X κ)
    (ξ : GeometricPoint B.X)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
    (hC : SmoothAlgebraicStackOfDimension C c)
    (p : StackOver.Hom B pt₀) (g : StackOver.Hom B C)
    (hf : p.left = g.left.vcomp C.toBase)
    (E₀ : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
    (HE : BehrendFantechiConeWitness hB hpt p E₀ r₁ r₀)
    (P₀ : RelativeDmCotangentPresentation (X := B.X) (S := C.X) g.left)
    (T : StackCotangentTransitivityForComposite (X := B.X) (B := C.X) (S := schemeStack S₀)
      g.left C.toBase hB.1 hC.1 hpt.1 P₀ (hf ▸ E₀.presentation))
    {G : DerivedCategory (DifferentialStackModules B.X)}
    (ψ : G ⟶ P₀.cotangentObject hB.1 hC.1)
    {α₀ : DerivedCategory.Q.obj E₀.resolution ⟶ G}
    {δ₀ : T.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj E₀.resolution)⟦(1 : ℤ)⟧}
    (src : Triangle.mk α₀ (ψ ≫ T.transitivity) δ₀ ∈ distTriang _)
    (R : RelativePerfectObstructionTheory (X := B.X) (Y := C.X) g.left hB.1 hC.1)
    (H : BehrendFantechiConeWitness hB hC g R s₁ s₀)
    (j₀ : DerivedCategory.Q.obj R.resolution ≅ G) (hp : R.presentation = P₀)
    (hm : HEq R.morphism (j₀.hom ≫ ψ))
    (hκ : κ = c + (s₀ : ℤ) - s₁)
    (restr : rationalChowReindex (X := B.X) hκ (openChowRestriction hB hX j hj κ A) =
      behrendFantechiVirtualClass hB hC g R H)
    {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (N : Type) [Fintype N] {V₀ : Scheme.{0}} (v₀ : StackInGroupoids.Hom (schemeStack V₀) Z₀.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v₀)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v₀)
    (rep : SpaceRep f₀.left v₀)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : N => 𝟙 V₀)) ≅ Over.mk rep.toBase))
    (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
    (HF : BehrendFantechiConeWitness hZ₀ hpt p₀ F₀ r₁ r₀)
    (comp : F₀.IsBaseChangeCompatible E₀ f₀.left (𝟙 (schemeStack S₀)) e₀)
    (flat : IsFlatMorphismDMStacks f₀.left) (pure : IsPureRelativeDimensionDMStacks f₀.left 0) :
    ∃ hk : κ = 0 + (r₀ : ℤ) - r₁,
      rationalChowReindex (X := B.X) hk (openChowRestriction hB hX j hj κ A) =
        rationalChowReindex (X := B.X) (Int.add_zero (0 + (r₀ : ℤ) - r₁))
          (rationalChowFlatPullback hB hZ₀ f₀ flat 0 pure (0 + (r₀ : ℤ) - r₁)
            (behrendFantechiVirtualClass hZ₀ hpt p₀ F₀ HF)) := by
  refine (bigJFixed_matched_class hB ξ hpt hC p g hf E₀ HE P₀ T ψ src R H j₀ hp hm hZ₀ p₀ f₀ N v₀
    hv hs rep split e₀ F₀ HF comp flat pure).elim fun hd eq => ⟨hκ.trans hd, ?_⟩
  exact ((rationalChowReindex_trans_apply hκ hd _).symm.trans
    (congrArg (fun y => rationalChowReindex (X := B.X) hd y) restr)).trans eq

end HodgeAtoms.Stack
