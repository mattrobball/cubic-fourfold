module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_record
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open TauCeti.AlgebraicGeometry.Spaces
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)



local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "out(" F ")" => (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) :
  StackOver.Hom (OnBase F) pt₀)

/-- The fixed cone and both sets of characters of the chosen arm
come from the same groupoid descent and marked quotient lines. -/
structure BigJAssembly.ArmComparison
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T(ℂ,1))) X.val}
    {actStrict : StrictSliceGroupAction (T(ℂ,1)) X.val}
    {act : DmStackGroupAction (G := (T(ℂ,1)).X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T(ℂ,1)).X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T(ℂ,1)).X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (_h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (σ : T' ⟶ T')
    {m : ℕ} (M₀ : Fin (m+1) → StackFiniteLocallyFreeModule
        (stackActionQuotient T' F (trivialCoherentAction (yonedaGrp.obj T') F.val)).X)
    (p : BigJAssembly.Arm F hF m) : Prop where
  witness :
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    ∃ θ : Cell((groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      IsStrictCoherentActionComparison A actStrict act.smul θ ∧
      ∃ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T(ℂ,1)) F
          (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val) X A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T(ℂ,1)) F
          (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val) X A α) act
        (coherentFixingCell (T(ℂ,1)) F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso ∧
      let i := coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α
      let S := Spec (CommRingCat.of ℂ)
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let out (Z : StackOver S) : StackOver.Hom Z base := StackOver.Hom.mk' Z.toBase (fun _ _ => rfl)
      let j : StackOver.Hom base base := 𝟙 base.toOver
      let Z := trivialEquivariantDMStack F hF 1
      ∃ (hA : SmoothAlgebraicStackOfDimension base 0)
        (cell : (i.left ≫ (out (OnBase X)).left : (OnBase F).X.toSchPseudofunctor ⟶ base.X.toSchPseudofunctor) ≅
          (out (OnBase F)).left ≫ j.left)
        (C : RelativeDmCotangentPresentation (out (OnBase F)).left)
        (W : SplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
        (P : GlobalTwoTermPresentation (OnBase F).X hF.1 (W.summand 1)),
        let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hA.1)
          i.left j.left cell D C φ W
        ∃ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀))
          (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀)),
          let E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hA.1 C _ P φ₀ h₀ h₁
          ∃ (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness (E := E) hF hA (out (OnBase F)) r₁ r₀)
            (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') F F
              (trivialCoherentAction (yonedaGrp.obj T') F.val) (𝟙 _) d)
            (corr : Module.End (Localization (equivariantChowDenominators.{0} 1)) (LocalizedEquivariantChow Z)),
            let π : StackInGroupoids.Hom (stackActionQuotient T' Z.stack Z.action).X (OnBase F).X :=
              (trivialActionQuotientProjection T' F d hd).left
            let k := 0 + (r₀ : ℤ) - r₁
            let ξ := behrendFantechiVirtualClass hF hA (out (OnBase F)) E H
            let lift := localizedHomogeneousChowClass Z k (trivialEquivariantChowLift 1 F hF hd k ξ)
            (∀ y : LocalizedEquivariantChow Z, RestrictedMovingEulerCorrection 1 F hF
              ((dmStackDerivedPullback i.left hX hF.1).obj K) desc Z π y (corr y)) ∧
            x = corr lift ∧
      ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        ((dmStackDerivedPullback i.left hX hF.1).obj K) desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
        ∃ (B : ℤ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin 1 →₀ ℤ) → ℕ) (support : List (Fin 1 →₀ ℤ)),
          0 ∉ support ∧ (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) ∧
          (∀ χ ∉ support, ρ 0 χ = 0 ∧ ρ (-1) χ = 0) ∧
          (∀ l χ, χ ≠ 0 → Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf 1 F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) ∧
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' F d hd).left
    let eu := fun B d w => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (pull B) d w)
    let q := (stackActionQuotientForget T' F (trivialCoherentAction (yonedaGrp.obj T') F.val)).left
    let twist := fun V a => stackFiniteLocallyFree_tensor V (stackFiniteLocallyFree_pullback q
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm a))
    ∃ (s : Idx ↪ Idx), s 0 = 0 ∧ (∀ i, σ ≫ ch (wt i) = ch (wt (s i))) ∧
    ∃ (R : Fin (m+1) → StackFiniteLocallyFreeModule (OnBase F).X) (a b : Fin (m+1) → Wt)
      (κ : Fin 1 →₀ ℤ),
      (∀ i y t, ((R i).pullback y).rank t = 1) ∧
      a (Fin.last m) ≠ 0 ∧ (∀ i, σ ≫ ch (a i) = ch (b i)) ∧ b (Fin.last m) ≠ 0 ∧ κ ≠ 0 ∧
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ = b (Fin.last m) ∧
      (∀ i, Nonempty ((M₀ i).carrier ≅ (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' F d hd).left (R i))
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T' F (trivialCoherentAction (yonedaGrp.obj T') F.val)).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm (a i)))).carrier)) ∧
      (∀ i y t, ((twist (pull (R i)) (b i)).pullback y).rank t = 1) ∧
      let N := fun i => twist (pull (R i)) (b i)
      (∀ i, localizedEquivariantChernCap Z (N i) 1 = eu (R i) 1 (b i)) ∧
      ∃ (hlast : b (Fin.last m) ≠ 0) (hone : ∀ j x t, ((R j).pullback x).rank t = 1),
      p = ⟨hA,E,r₁,r₀,H,d,hd,B,ρ,support,s,R,b,hlast,hone⟩

/-- The signed metric on the coarse space is evaluated by the same
fixed cone and weighted lines after pullback to the common cover. -/
theorem bigJFixed_arm_evaluation
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T(ℂ,1))) X.val}
    {actStrict : StrictSliceGroupAction (T(ℂ,1)) X.val}
    {act : DmStackGroupAction (G := (T(ℂ,1)).X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T(ℂ,1)).X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T(ℂ,1)).X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj S₀)} (π₀ : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π₀.left)
    (c e : Λ →+* Laur) (σ : T' ⟶ T') (hρ : TauCeti.GroupScheme.IsIsogeny σ)
    (χ χ' : Wt) (hχ : σ ≫ ch χ = ch χ')
    (hc₀ : c (algebraMap _ Λ (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1)
    (he₀ : e (algebraMap _ Λ (equivariantChowCharacterGenerator (r := 1) χ')) = LaurentPolynomial.T 1)
    {m : ℕ} (M₀ : Fin (m+1) → StackFiniteLocallyFreeModule
        (stackActionQuotient T' F (trivialCoherentAction (yonedaGrp.obj T') F.val)).X)
    (rank : ∀ i y t, ((M₀ i).pullback y).rank t = 1) :
    let Q := trivialEquivariantDMStack F hF 1
    ¬ IsNilpotent (localizedEquivariantChernCap Q (M₀ (Fin.last m)) 1) →
    ∀ (ψ : Cap(Q)ˣ), ↑ψ = localizedEquivariantChernCap Q (M₀ (Fin.last m)) 1 →
    ∀ {J : Type} (P : J → Polynomial
      (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
      (d : Fin m → ℕ) (table : ℕ → J → Laur),
    let scalar := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
    let z := localizedTrivialActionBettiCycleClass 1 F hF hproper π₀ hc
    let op := fun t : ℕ => (-1 : Cap(Q))^(t+1) *
      (↑(ψ ^ (-(t : ℤ) - 1)) : Cap(Q)) * (List.ofFn fun j : Fin m =>
        localizedEquivariantChernCap Q (M₀ j.castSucc) 1 ^ d j).reverse.prod
    (∀ t j, scalar (z c (op t x)) (P j) = (-1 : Laur)^(t+1) * table t j) →
    ∃ p : BigJAssembly.Arm F hF m,
    BigJAssembly.ArmComparison L h σ M₀ p ∧
    let Z := trivialEquivariantDMStack F hF 1
    let k := 0 + (p.r₀ : ℤ) - p.r₁
    let ξ := behrendFantechiVirtualClass hF p.hA out(F) p.O p.H
    let lift := localizedHomogeneousChowClass Z k (trivialEquivariantChowLift 1 F hF p.hd k ξ)
    let B := p.B
    let ρ := p.rank
    let support := p.support
    let s := p.s
    let R := p.line
    let b := p.weight
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' F p.d p.hd).left
    let eu := fun B d w => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (pull B) d w)
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let prod := fun (L : List Idx) (B : Idx → StackFiniteLocallyFreeModule (OnBase F).X) (r : Idx → ℕ) =>
      (L.map fun i => eu (B i) (r i) (wt i)).prod
    let B₀ := B 0
    let B₁ := B (-1)
    let t₀ := ρ 0
    let t₁ := ρ (-1)
    let C₀ := Function.extend s B₀ (fun _ => stackFiniteLocallyFree_zero _)
    let C₁ := Function.extend s B₁ (fun _ => stackFiniteLocallyFree_zero _)
    let d₀ := Function.extend s t₀ (fun _ => 0)
    let d₁ := Function.extend s t₁ (fun _ => 0)
    0 ∉ support.map s ∧ (∀ i ∉ support.map s, d₀ i = 0 ∧ d₁ i = 0) ∧
    ∀ (U : List Idx), U.Nodup → 0 ∉ U → support.map s ⊆ U →
    (∀ i x t, ((C₀ i).pullback x).rank t = d₀ i) ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = d₁ i) ∧
    ∃ y' : LocalizedEquivariantChow Z, prod U C₀ d₀ y' = prod U C₁ d₁ lift ∧
    let f := fun j => eu (stackFiniteLocallyFree_pullback (𝟙 (OnBase F).X.toSchPseudofunctor)
      (R j)) 1 (b j)
    ∀ (ψ' : Cap(Z)ˣ), ↑ψ' = f (Fin.last m) →
    ∀ (t : ℕ) (j : J),
    let op' := (-1 : Cap(Z))^(t+1) * (↑(ψ' ^ (-(t : ℤ) - 1)) : Cap(Z)) *
      (List.ofFn fun i : Fin m => f i.castSucc ^ d i).reverse.prod
    scalar (z e (op' y')) (P j) = (-1 : Laur)^(t+1) * table t j := by
  intro Q hn ψ hψ J P d table scalar z op ht
  obtain ⟨p,hp,compat⟩ :=
    bigJFixed_arm_record L h hproper π₀ hc c e σ hρ χ χ' hχ hc₀ he₀ M₀ rank hn ψ hψ
  refine ⟨p,⟨compat⟩,hp.1,hp.2.1,?_⟩
  intro U nd nz sub
  obtain ⟨a,b,y',eq,rel⟩ := hp.2.2 U nd nz sub
  refine ⟨a,b,y',eq,?_⟩
  intro f ψ' hψ' t j op'
  exact (congrArg (fun v => scalar v (P j)) (rel ψ' hψ' d t).symm).trans (ht t j)
end HodgeAtoms
