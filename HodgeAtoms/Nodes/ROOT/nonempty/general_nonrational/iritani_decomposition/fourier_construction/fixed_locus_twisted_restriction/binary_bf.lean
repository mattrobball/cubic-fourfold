module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.diagonal_pullback

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

set_option cleanup.letToHave false in
/-- Matching a head and a tail along a smooth target. The refined diagonal
pullback of the exterior product computes the class of the matched theory. -/
theorem bigJFixed_binary_bf {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n t : ℤ} {r s r₀ s₀ t₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D t)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (H : BehrendFantechiConeWitness hX hA i E r r₀)
    (I : BehrendFantechiConeWitness hY hB j F s s₀)
    (J : BehrendFantechiConeWitness hP hD k G (r+s) t₀)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left) :
    let α := (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e E.presentation G.presentation).val
    let β := (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f F.presentation G.presentation).val
    let U := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)
    let V := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)
    letI : U.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)).choose
    letI : V.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)).choose
    ∀ (L R : CochainComplex (DifferentialStackModules P.X) ℤ)
      (ι₁ : (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ L)
      (ι : (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj F.resolution ≅ R)
      (ψ : Q.obj (L ⊞ R) ⟶ G.presentation.cotangentObject hP.1 hD.1),
      G.resolution = (L ⊞ R) → HEq G.morphism ψ →
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)).app E.resolution ≫
        Q.map ι₁.hom ≫ Q.map (biprod.inl : L ⟶ (L ⊞ R)) ≫ ψ = (dmStackDerivedPullback x.left hX.1 hP.1).map E.morphism ≫ α →
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)).app F.resolution ≫
        Q.map ι.hom ≫ Q.map (biprod.inr : R ⟶ (L ⊞ R)) ≫ ψ = (dmStackDerivedPullback y.left hY.1 hP.1).map F.morphism ≫ β →
    let a := l + (r₀ : ℤ) - r
    let b := n + (s₀ : ℤ) - s
    let c := t + (t₀ : ℤ) - ((r+s : ℕ) : ℤ)
    ∀ (_degree : a+b = c) (_ : 0 ≤ l + (r₀ : ℤ))
      {Z : Over (Spec (CommRingCat.of K))} {m₁ m₀ δ : ℕ}
      (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
      (hT : IsSeparatedDMFiniteType (schemeOverStack sq(Z)))
      (_smooth : SmoothAlgebraicStackOfDimension (schemeOverStack Z) δ)
      (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
      (test : StackOver.Hom P (schemeOverStack sq(Z)))
      (diag : StackOver.Hom (schemeOverStack Z) (schemeOverStack sq(Z)))
      (_ : diag.left = schemeStackMap (pullback.lift (𝟙 Z.left) (𝟙 Z.left) rfl))
      (reg : IsStackRegularClosedImmersionOfCodimension δ diag.left),
    let Q := StackOver.twoFibreProduct test diag
    let g : StackInGroupoids.Hom Q.X P.X := (StackOver.twoFibreProductFst test diag).left
    let u : StackInGroupoids.Hom Q.X (schemeStack Z.left) := (StackOver.twoFibreProductSnd test diag).left
    let hQ : IsSeparatedDMFiniteType Q := twoFibreProduct_dmFiniteType hZ hT hP diag test
    let z : StackInGroupoids.Hom (schemeStack Z.left) (schemeStack (Spec (CommRingCat.of K))) :=
      schemeStackMap Z.hom
    let t₁ : StackInGroupoids.Hom P.X (schemeStack Z.left) :=
      test.left.vcomp (schemeStackMap (pullback.fst Z.hom Z.hom))
    let t₂ : StackInGroupoids.Hom P.X (schemeStack Z.left) :=
      test.left.vcomp (schemeStackMap (pullback.snd Z.hom Z.hom))
    ∀ (q : StackOver.Hom Q D)
      (_ : q = @CategoryStruct.comp _ _ Q.toOver P.toOver D.toOver
        (StackOver.twoFibreProductFst test diag) k)
      (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := D.X) q.left hQ.1 hD.1)
      (hE' : BehrendFantechiConeWitness (E := E') hQ hD q m₁ m₀)
      (ε₁ : Cell(Q.X, schemeStack Z.left; g.vcomp t₁, u))
      (ε₂ : Cell(Q.X, schemeStack Z.left; g.vcomp t₂, u))
      (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of K)); t₁.vcomp z, k.left.vcomp D.toBase))
      (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of K)); t₂.vcomp z, k.left.vcomp D.toBase))
      (pres : RelativeDmCotangentPresentation z) (Ω : Mod[schemeStack Z.left])
      (_ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Z.left).toSchPseudofunctor)) Ω)
      (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
      (tri : CoincidenceTriangle hQ.1 hS G (DerivedCategory.Q.obj E'.resolution) t₁ t₂ z D.toBase
        g u ε₁ ε₂ d₁ d₂ pres φ)
      (_ : ∀ dQ : Cell(Q.X, schemeStack (Spec (CommRingCat.of K)); u.vcomp z, q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hQ.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ E'.morphism =
          (dmStackDerivedPullback u (SDM Z.left) hQ.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hQ.1 hS hD.1 z q.left u D.toBase dQ pres
              E'.presentation).val)
      (hd : a + b - δ = t + (m₀ : ℤ) - m₁),
        rationalChowReindex (X := Q.X) hd (refinedGysin hZ hT hP diag test δ reg (a + b)
          ((bigJFixed_chow_product hX hY hP x y xy a b).exists.choose
            (behrendFantechiVirtualClass hX hA i E H) (behrendFantechiVirtualClass hY hB j F I))) =
          behrendFantechiVirtualClass hQ hD q E' hE' := by
  intro α β U V L R l' ι ψ res morph left right a b c degree hn
    Z m₁ m₀ δ hZ hT smooth hS test diag hdiag reg Q g u' hQ z t₁ t₂
    q hq E' hE' ε₁ ε₂ d₁ d₂ pres Ω hΩ φ tri node hd
  have product := bigJFixed_product_formula hX hY hP x y xy hA hB hD i j k E F G H I J
    u v uv e f L R l' ι ψ res morph left right degree hn
  have shift := congrArg (fun w : ℤ => w - δ) degree
  have matched := behrendFantechiVirtualClass_diagonalPullback hP hZ hT hD smooth hS
    k test diag hdiag reg G J q hq E' hE' ε₁ ε₂ d₁ d₂ pres Ω hΩ φ tri node (shift.symm.trans hd)
  rw [← product, refinedGysin_reindex hZ hT hP diag test δ reg degree shift,
    rationalChowReindex_trans_apply] at matched
  exact matched

end HodgeAtoms.Stack
