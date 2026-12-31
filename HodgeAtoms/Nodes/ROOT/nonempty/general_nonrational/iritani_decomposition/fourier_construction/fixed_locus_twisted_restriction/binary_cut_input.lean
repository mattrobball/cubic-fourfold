module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_arms
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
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
/-- **Input of the binary class, cut case.** For a class on a stack with an open part
and a flat map of relative dimension zero from the open part to a stack with a theory over
the point: the data of `bigJFixed_binary_arms` exist. These are a seed, arms and a centre
with their theories, a product theory of a class on a stack `T`, the product `P` of `T`
with the centre, a smooth scheme `Z` with a test map from `P` to its square, a stack `W`
equivalent to the given stack and to the diagonal cut of `P` such that the given class is
the diagonal cut of the product class, an open immersion of the open part into the cut,
and the normalization on the open part for every theory on `P` which is the sum of the
theory of `T` and the theory of the centre over a product base. The field says that
whatever follows from such data holds. -/
structure BigJFixedCutInput
    {X B : StackOver S₀}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (j : StackOver.Hom B X) (hj : Open(B,X; j.left))
    {κ : ℤ} (cls : rationalChowGroup X.X κ)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
      {m₁ m₀ : ℕ}
      {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
      (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
      (N : Type) [Fintype N] {V₀ : Scheme.{0}}
      (v₀ : StackInGroupoids.Hom (schemeStack V₀) Z₀.X)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v₀)
      (hs : IsRepresentableWith (HoldsViaSome @Surjective) v₀)
      (rep : SpaceRep f₀.left v₀)
      (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : N => 𝟙 V₀)) ≅ Over.mk rep.toBase))
      (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
      (HF : BehrendFantechiConeWitness hZ₀ hpt p₀ F₀ m₁ m₀)
      (flat : IsFlatMorphismDMStacks f₀.left) (pure : IsPureRelativeDimensionDMStacks f₀.left 0) : Prop where
  elim : ∀ goal : Prop,
    (∀ {C₀ : StackOver S₀} {n : ℕ} {R : Fin n → StackOver S₀}
    (hC₀ : IsSeparatedDMFiniteType C₀) (hR : ∀ j, IsSeparatedDMFiniteType (R j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    {i₀ : StackOver.Hom C₀ A₀}
    (E₀ : RelativePerfectObstructionTheory i₀.left hC₀.1 hA₀.1)
    {A : Fin n → StackOver S₀} {l : Fin n → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (R j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hR j).1 (hA j).1)
    (ρ₁ ρ₀ : ℕ) (s₁ s₀ : Fin n → ℕ)
    {K : StackOver S₀} (hK : IsSeparatedDMFiniteType K)
    {A' : StackOver S₀} {l' : ℤ} (hA' : SmoothAlgebraicStackOfDimension A' l')
    (i' : StackOver.Hom K A')
    (E' : RelativePerfectObstructionTheory i'.left hK.1 hA'.1)
    {c₁ c₀ : ℕ} (H' : BehrendFantechiConeWitness hK hA' i' E' c₁ c₀)
    {T P : StackOver S₀} (hT : IsSeparatedDMFiniteType T) (hP : IsSeparatedDMFiniteType P)
    (τ₀ : StackOver.Hom T C₀) (τ : ∀ j : Fin n, StackOver.Hom T (R j))
    (U : Σ d : ℤ, rationalChowGroup T.X d)
    (th : BigJProductTheory hC₀ hR hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hT τ₀ τ U)
    (x : StackOver.Hom P T) (y : StackOver.Hom P K)
    (cart : IsTwoCartesian x.left y.left T.toBase K.toBase)
    {W : StackOver S₀}
    (hW : IsSeparatedDMFiniteType W)
    (e : StackOver.Hom X W) (_ee : e.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hW e)
    {Z : Over (Spec (CommRingCat.of ℂ))} {δ : ℕ}
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (hZ₂ : IsSeparatedDMFiniteType (schemeOverStack sq(Z)))
    (_smooth : SmoothAlgebraicStackOfDimension (schemeOverStack Z) δ)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (test : StackOver.Hom P (schemeOverStack sq(Z)))
    (diag : StackOver.Hom (schemeOverStack Z) (schemeOverStack sq(Z)))
    (_hdiag : diag.left = schemeStackMap (pullback.lift (𝟙 Z.left) (𝟙 Z.left) rfl))
    (reg : IsStackRegularClosedImmersionOfCodimension δ diag.left),
    let a : ℤ := U.1 + (l' + (c₀ : ℤ) - c₁)
    let V : rationalChowGroup P.X a :=
      (bigJFixed_chow_product hT hK hP x y cart U.1 (l' + (c₀ : ℤ) - c₁)).exists.choose U.2
        (behrendFantechiVirtualClass hK hA' i' E' H')
    let Q₀ := StackOver.twoFibreProduct test diag
    let hQ₀ : IsSeparatedDMFiniteType Q₀ := twoFibreProduct_dmFiniteType hZ hZ₂ hP diag test
    ∀ (f : StackOver.Hom Q₀ W) (_ : f.left.IsFiberwiseEquiv)
      (hfp : IsProperMorphismDMStacks hQ₀ hW f) (hκ : κ = a - δ)
      (_model : chowProperPushforward ℂ (a - δ) hX hW e hp (rationalChowReindex hκ cls) =
        chowProperPushforward ℂ (a - δ) hQ₀ hW f hfp (refinedGysin hZ hZ₂ hP diag test δ reg a V))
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
    ∀ [Nonempty (StackPoints Z₀.X)] [Nonempty N]
      (_norm : ∀ (D : StackOver S₀) (t : ℤ) (hD : SmoothAlgebraicStackOfDimension D t)
        (k : StackOver.Hom P D) (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
        (r₁ r₀ : ℕ) (L : TheorySummand th.G G x.left) (Rc : TheorySummand E' G y.left),
        L.IsSum Rc → L.IsProduct Rc → t = th.t + l' → r₁ = th.r₁ + c₁ → r₀ = th.r₀ + c₀ →
        ∃ (q : StackOver.Hom B D) (_ : q.left = g.vcomp k.left)
          (M : DerivedCategory (DifferentialStackModules B.X))
          (P₀ : RelativeDmCotangentPresentation q.left)
          (ψ₀ : M ⟶ P₀.cotangentObject hB.1 hD.1)
          (_ : IsIso ((homologyFunctor _ 0).map ψ₀))
          (_ : Epi ((homologyFunctor _ (-1)).map ψ₀))
          (ε₁ : Cell(B.X, schemeStack Z.left; g.vcomp t₁, u))
          (ε₂ : Cell(B.X, schemeStack Z.left; g.vcomp t₂, u))
          (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp z, k.left.vcomp D.toBase))
          (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp z, k.left.vcomp D.toBase))
          (pres : RelativeDmCotangentPresentation z) (Ω : Mod[schemeStack Z.left])
          (_ : SheafOfModules.isFiniteLocallyFree
            (ringCatSheaf (structureSheafCommRing (schemeStack Z.left).toSchPseudofunctor)) Ω)
          (_ : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
            (structureSheafComparison B.X).inv).obj (dmModulePullbackObj (SDM Z.left) hB.1 u Ω)) δ)
          (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
          (tri : CoincidenceTriangle hB.1 hS G M t₁ t₂ z D.toBase g u ε₁ ε₂ d₁ d₂ pres φ)
          (_ : ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z, q.left.vcomp D.toBase),
            single(u,(SDM Z.left),hB.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ ψ₀ =
              (dmStackDerivedPullback u (SDM Z.left) hB.1).map φ.hom ≫
                (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
                  P₀).val)
          (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
          (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
          (_ : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
          (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
            q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
          (α₀ : DerivedCategory.Q.obj F.resolution ⟶ M)
          (δ₀ : Tr.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj F.resolution)⟦(1 : ℤ)⟧)
          (_ : Triangle.mk α₀ (ψ₀ ≫ Tr.transitivity) δ₀ ∈
            distTriang (DerivedCategory (DifferentialStackModules B.X)))
          (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
            p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀))),
          F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀),
      goal) → goal

/-- **The binary class from the input of the cut case.** If a class on a stack has the
input of the cut case, then its restriction to the open part is the flat pullback of the
virtual class of the theory over the point. -/
theorem bigJFixed_cut_input
    {X B : StackOver S₀}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (j : StackOver.Hom B X) (hj : Open(B,X; j.left))
    {κ : ℤ} (cls : rationalChowGroup X.X κ)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
      {m₁ m₀ : ℕ}
      {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
      (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
      (N : Type) [Fintype N] {V₀ : Scheme.{0}}
      (v₀ : StackInGroupoids.Hom (schemeStack V₀) Z₀.X)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v₀)
      (hs : IsRepresentableWith (HoldsViaSome @Surjective) v₀)
      (rep : SpaceRep f₀.left v₀)
      (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : N => 𝟙 V₀)) ≅ Over.mk rep.toBase))
      (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
      (HF : BehrendFantechiConeWitness hZ₀ hpt p₀ F₀ m₁ m₀)
      (flat : IsFlatMorphismDMStacks f₀.left) (pure : IsPureRelativeDimensionDMStacks f₀.left 0)
    (input : BigJFixedCutInput hX hB j hj cls hpt hZ₀ p₀ f₀ N v₀ hv hs rep split F₀ HF flat pure) :
      let dim := 0 + (m₀ : ℤ) - m₁
      ∃ hk : κ = dim,
        rationalChowReindex (X := B.X) hk (openChowRestriction hB hX j hj κ cls) =
          rationalChowReindex (X := B.X) (Int.add_zero dim)
            (rationalChowFlatPullback hB hZ₀ f₀ flat 0 pure dim
              (behrendFantechiVirtualClass hZ₀ hpt p₀ F₀ HF)) := by
  refine input.elim _ ?_
  intro C₀ n R hC₀ hR A₀ l₀ hA₀ i₀ E₀ A l hA i E ρ₁ ρ₀ s₁ s₀ K hK A' l' hA' i' E' c₁ c₀ H' T P hT
    hP τ₀ τ U th x y cart W hW e ee hp Z δ hZ hZ₂ smooth hS test diag hdiag reg a V Q₀ hQ₀ f ef hfp
    hκ model w cell ho g u z t₁ t₂ hne hN norm
  exact bigJFixed_binary_arms hC₀ hR hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hK hA' i' E' H' hT hP τ₀ τ U th x y
    cart hX hW hB e ee hp j hj cls hZ hZ₂ smooth hS test diag hdiag reg f ef hfp hκ model w cell
    ho hpt hZ₀ p₀ f₀ N v₀ hv hs rep split F₀ HF flat pure norm

end HodgeAtoms.Stack
