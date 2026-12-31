module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_power

public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms.BigJAssembly
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B

local notation "Poly(" X ")" => Polynomial (OrdinaryCohomologyRing X ℂ)
local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom
local notation "gr(" X "," d ")" => DirectSum.summand ℂ (cohomologyPart X) d

set_option cleanup.letToHave false

/-- On a product diagonal, the signed arm integral and central evaluation
give the full tuple identity for the corrected tower on its refined cycle. -/
theorem matchedTower (req : Request) (tup : req.T) {n h : ℕ} {ιB : Type}
    (hn : req.n = n+1) (incl : Fin (n+1) ↪ Fin req.s) (σ : Fin h → Fin req.s)
    {I : Type} [Fintype I] (d : I → ℕ)
    (F₀ : SmoothProjectiveComplexVariety)
    [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F₀))
    (hφ : ∀ i, φ i ∈ gr(F₀,d i)) :
    let Pow : ℕ → SmoothProjectiveComplexVariety := fun k =>
      @SmoothProjectiveComplexVariety.mk (schemePower F₀.over k).left
        (schemePower_projective_integral F₀ k).1 (schemePower F₀.over k).hom
        (by
          have := schemePower_smoothOfRelativeDimension F₀.over (TopologicalSpace.dim F₀.over.left) k
          exact SmoothOfRelativeDimension.smooth (k * TopologicalSpace.dim F₀.over.left) _)
        (schemePower_projective_integral F₀ k).2.2.1
    let π := fun k (i : Fin k) => (Over.homMk (WidePullback.π (fun _ : Fin k => F₀.over.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F₀.over k ⟶ F₀.over)
    let Y₀ := Pow (n+1)
    let irrAll : ∀ Z : SmoothProjectiveComplexVariety, IrreducibleSpace Z.over.left :=
      fun Z => inferInstanceAs (IrreducibleSpace Z.over.left)
    let lftAll : ∀ Z : SmoothProjectiveComplexVariety, LocallyOfFiniteType Z.over.hom :=
      fun Z => inferInstanceAs (LocallyOfFiniteType Z.over.hom)
    let _ : IrreducibleSpace Y₀.over.left := irrAll Y₀
    let _ : LocallyOfFiniteType Y₀.over.hom := lftAll Y₀
    ∀ (L₀ U₀ R₀ : SmoothProjectiveComplexVariety)
    (D m : ℕ) [SmoothOfRelativeDimension D L₀.over.hom] [SmoothOfRelativeDimension m U₀.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y₀.over.left + m) R₀.over.hom]
    (a : L₀.over ⟶ Y₀.over) (b : R₀.over ⟶ Y₀.over) (s : R₀.over ⟶ U₀.over)
    [IsProper a.left] [IsProper b.left]
    (_hr : IsPullback b.left s.left Y₀.over.hom U₀.over.hom)
    (_hN : Stacks.AlgebraicGeometry.RelativeDimension Y₀.over.hom (TopologicalSpace.dim Y₀.over.left)),
    let Y := Y₀.over
    let L := L₀.over
    let R := R₀.over
    let N := TopologicalSpace.dim Y₀.over.left
    let F := D + m
    letI : IsLocallyNoetherian L.left := LocallyOfFiniteType.isLocallyNoetherian L.hom
    letI : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
    letI : LocallyOfFiniteType (L.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType L.hom)
    letI : LocallyOfFiniteType (R.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType R.hom)
    let W : Over S₀ := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.hom))
    let T : Over S₀ := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
    ∀ [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
      [LocallyOfFiniteType W.hom] [LocallyOfFiniteType (W.left ↘ S₀)]
      [SmoothOfRelativeDimension F W.hom]
      (inc : W.left ⟶ T.left)
      (_ : inc ≫ pullback.fst L.hom R.hom = pullback.fst a.left b.left)
      (_ : inc ≫ pullback.snd L.hom R.hom = pullback.snd a.left b.left)
      (hL : IsSeparatedDMFiniteType (schemeOverStack L))
      (hR : IsSeparatedDMFiniteType (schemeOverStack R))
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (hW : IsSeparatedDMFiniteType (schemeOverStack W))
      (x : StackOver.Hom (schemeOverStack T) (schemeOverStack L))
      (_ : x.left = schemeStackMap (pullback.fst L.hom R.hom))
      (y : StackOver.Hom (schemeOverStack T) (schemeOverStack R))
      (_ : y.left = schemeStackMap (pullback.snd L.hom R.hom))
      (_ : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase)
      (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
      (_ : ι.left = schemeStackMap inc)
      (reg : IsStackRegularClosedImmersionOfCodimension N ι.left),
    ∀ {X C P : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
      (hC : IsSeparatedDMFiniteType C) (hP : IsSeparatedDMFiniteType P)
      (p₁ : StackOver.Hom P X) (p₂ : StackOver.Hom P C)
      (xy : IsTwoCartesian p₁.left p₂.left X.toBase C.toBase)
      (f : StackOver.Hom X (schemeOverStack L)) (_ : IsProperMorphismDMStacks hX hL f)
      (g : StackOver.Hom C (schemeOverStack R)) (_ : IsProperMorphismDMStacks hC hR g)
      (test : StackOver.Hom P (schemeOverStack T)) (_ : IsProperMorphismDMStacks hP hT test)
      (_ : (test.left ≫ x.left : P.X.toSchPseudofunctor ⟶ (schemeStack L.left).toSchPseudofunctor) ≅
        p₁.left ≫ f.left)
      (_ : (test.left ≫ y.left : P.X.toSchPseudofunctor ⟶ (schemeStack R.left).toSchPseudofunctor) ≅
        p₂.left ≫ g.left),
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let q : StackOver.Hom Q (schemeOverStack W) := StackOver.twoFibreProductSnd test ι
    ∀ (_ : IsProperMorphismDMStacks hQ hW q),
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
        ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    ∀ (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (_ : dmFiniteTypeProperStacks.IsProperStack Q)
      (H : FppfSliceStack S₀) (hH : IsSeparatedDMFiniteType (Base(H)))
      (prH : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      {MH : Over (AlgSpace.ofScheme.obj S₀)} (πH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace MH))
      (hcH : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 MH.left πH.left)
      {dH : _} (hdH : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) dH)
      (ρH : StackOver.Hom Q (Base(H))) (hρH : IsProperMorphismDMStacks hQ hH ρH)
      (evH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj W)))
      (_ : ∀ x, (q.left.app ⟨op S₀⟩).toFunctor.obj x =
        (evH.left.app ⟨op S₀⟩).toFunctor.obj ((ρH.left.app ⟨op S₀⟩).toFunctor.obj x))
      (_ : dmFiniteTypeProperStacks.IsProperStack X)
      (K : FppfSliceStack S₀) (hK : IsSeparatedDMFiniteType (Base(K)))
      (prK : dmFiniteTypeProperStacks.IsProperStack (Base(K)))
      {MK : Over (AlgSpace.ofScheme.obj S₀)} (πK : StackOver.Hom (Base(K)) (StackOver.ofAlgSpace MK))
      (hcK : coarseModuliSpaceDMStack (Base(K)) hK.1 hK.2.1 hK.2.2 MK.left πK.left)
      {dK : _} (hdK : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) K K
        (trivialCoherentAction (yonedaGrp.obj Tgrp) K.val) (𝟙 _) dK)
      (ρK : StackOver.Hom X (Base(K))) (hρK : IsProperMorphismDMStacks hX hK ρK)
      (evK : StackOver.Hom (Base(K)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj L)))
      (_ : ∀ x, (f.left.app ⟨op S₀⟩).toFunctor.obj x =
        (evK.left.app ⟨op S₀⟩).toFunctor.obj ((ρK.left.app ⟨op S₀⟩).toFunctor.obj x))
      (_ : dmFiniteTypeProperStacks.IsProperStack C)
      (D' : FppfSliceStack S₀) (hD : IsSeparatedDMFiniteType (Base(D')))
      (prD : dmFiniteTypeProperStacks.IsProperStack (Base(D')))
      {MD : Over (AlgSpace.ofScheme.obj S₀)} (πD : StackOver.Hom (Base(D')) (StackOver.ofAlgSpace MD))
      (hcD : coarseModuliSpaceDMStack (Base(D')) hD.1 hD.2.1 hD.2.2 MD.left πD.left)
      {dD : _} (hdD : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) D' D'
        (trivialCoherentAction (yonedaGrp.obj Tgrp) D'.val) (𝟙 _) dD)
      (ρD : StackOver.Hom C (Base(D'))) (hρD : IsProperMorphismDMStacks hC hD ρD)
      (evD : StackOver.Hom (Base(D')) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj R)))
      (_ : ∀ x, (g.left.app ⟨op S₀⟩).toFunctor.obj x =
        (evD.left.app ⟨op S₀⟩).toFunctor.obj ((ρD.left.app ⟨op S₀⟩).toFunctor.obj x)),
    let cmpH := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap W (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id W)
    let rH := cmpH.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH πH hcH evH).val).hom
    let cmpK := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap L (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id L)
    let rK := cmpK.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hK πK hcK evK).val).hom
    let cmpD := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap R (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id R)
    let rD := cmpD.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hD πD hcD evD).val).hom
    let u₀ := StackOver.twoFibreProductFst test ι
    let f₀ : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u₀ ≫ p₁
    let g₀ : StackOver.Hom Q C := show Q.toOver ⟶ C.toOver from u₀ ≫ p₂
    let ZH := trivialEquivariantDMStack H hH 1
    let ZK := trivialEquivariantDMStack K hK 1
    let ZD := trivialEquivariantDMStack D' hD 1
    let IX := Σ i, rationalChowGroup X.X i
    let JC := Σ j, rationalChowGroup C.X j
    let left := fun i : IX => localizedHomogeneousChowClass ZK i.1
      (trivialEquivariantChowLift 1 K hK hdK i.1 (chowProperPushforward ℂ i.1 hX hK ρK hρK i.2))
    let right := fun j : JC => localizedHomogeneousChowClass ZD j.1
      (trivialEquivariantChowLift 1 D' hD hdD j.1 (chowProperPushforward ℂ j.1 hC hD ρD hρD j.2))
    ∀ (pK : StackInGroupoids.Hom (Base(H)).X (Base(K)).X)
      (pD : StackInGroupoids.Hom (Base(H)).X (Base(D')).X),
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρH.left.vcomp pK) (f₀.left.vcomp ρK.left)) →
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρH.left.vcomp pD) (g₀.left.vcomp ρD.left)) →
    ∀ (B₁ B₀ : Wts(K)) (C₁ C₀ : Wts(D')) (r₁ r₀ s₁ s₀ : Idx → ℕ),
    (∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = r₁ i) →
    (∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = r₀ i) →
    (∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = s₁ i) →
    (∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = s₀ i) →
    ∀ list : List Idx, 0 ∉ list → list.Nodup →
    (∀ i ∉ list, r₁ i = 0) → (∀ i ∉ list, r₀ i = 0) →
    (∀ i ∉ list, s₁ i = 0) → (∀ i ∉ list, s₀ i = 0) →
    let χ := fun i : Idx =>
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let projH : StackInGroupoids.Hom (stackActionQuotient Tgrp ZH.stack ZH.action).X (Base(H)).X := (trivialActionQuotientProjection Tgrp H dH hdH).left
    let projK : StackInGroupoids.Hom (stackActionQuotient Tgrp ZK.stack ZK.action).X (Base(K)).X := (trivialActionQuotientProjection Tgrp K dK hdK).left
    let eK := fun (B : Wts(K)) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap ZK
        (characterWeightEulerFactor ZK (PB(projK, B i)) (ρ i) (χ i))).prod
    let projD : StackInGroupoids.Hom (stackActionQuotient Tgrp ZD.stack ZD.action).X (Base(D')).X := (trivialActionQuotientProjection Tgrp D' dD hdD).left
    let eD := fun (B : Wts(D')) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap ZD
        (characterWeightEulerFactor ZD (PB(projD, B i)) (ρ i) (χ i))).prod
    let pk := fun (B : Wts(K)) i => PB(pK,B i)
    let pd := fun (C : Wts(D')) i => PB(pD,C i)
    ∀ (i₀ : IX) (j₀ : JC) (w : LocalizedEquivariantChow ZK) (cen : LocalizedEquivariantChow ZD),
    eK B₀ r₀ w = eK B₁ r₁ (left i₀) → eD C₀ s₀ cen = eD C₁ s₁ (right j₀) →
    let dim := i₀.1+j₀.1-N
    let V := chowProperPushforward ℂ dim hQ hH ρH hρH
      (refinedGysin hW hT hP ι test N reg (i₀.1+j₀.1)
        ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i₀.1 j₀.1).exists.choose i₀.2 j₀.2))
    let u := incl.trans Fin.castSuccEmb
    let J := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
      (Polynomial.mapRingHom (pull l).toRingHom)
    let P' := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
      (Polynomial.mapRingHom (pull r).toRingHom)
    let G := Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rD).toRingHom
    let H' := complexAlgebraicSpaceRealization.obj MH
    ∀ (q₀ : Fin (n+1) → ℕ)
      (K₀ : Fin (n+1) → TopCat.{0}) (r₀' : ∀ i, C(K₀ i,ComplexPoint F₀.over))
      (A : ∀ i, Poly(K₀ i)) (B : Fin (n+1) → Polynomial (CohomologyRing L₀))
      (free : Fin (req.s+1) → Polynomial (CohomologyRing R₀)),
    let φK := fun i j => Polynomial.C (ordinaryCohomologyPullback ℂ (r₀' i) (φ j))
    let φL := fun i j => Polynomial.C (pull a (pull (π (n+1) i) (φ j)))
    let δ := fun i j => G (Polynomial.C (pull b (pull (π (n+1) i) (dualVectors F₀ φ j))))
    (∀ i, (A i).map θ(K₀ i) = (-1 : ℂ)^q₀ i • A i) →
    (∀ i, (B i).map θ(ComplexPoint L) = (-1 : ℂ)^q₀ i • B i) →
    let w' := Function.extend u (fun i => J (B i)) (fun j => P' (free j))
    let v := fun e : Fin (n+1) → I =>
      Function.extend u (fun i => δ i (e i)) (fun j => G (free j))
    ∀ scalar : LocalizedEquivariantChow ZH →+ Laur,
    (∀ c, scalar c = bigJFixed_componentScalar H'
      (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff c) (List.ofFn w').prod) →
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let count := fun j => (slots (incl j)).card
    let unused := (Finset.univ.map incl)ᶜ
    ∀ (lines : ∀ j, Fin (count j+1) → StackFiniteLocallyFreeModule (Base(K)).X)
    (η : ∀ j, Fin (count j+1) → ULift.{0} (Fin 1) →₀ ℤ)
    (_ : ∀ j, η j (Fin.last (count j)) ≠ 0)
    (_ : ∀ j i z t, ((lines j i).pullback z).rank t = 1)
    (bundles : Fin (n+1) → ιB → StackFiniteLocallyFreeModule (Base(D')).X) (ranks : ιB → ℕ)
    (_ : ∀ i j z t, ((bundles i j).pullback z).rank t = ranks j)
    (cot : Fin (req.s+1) → StackFiniteLocallyFreeModule (Base(D')).X)
    (_ : ∀ i z t, ((cot i).pullback z).rank t = 1)
    (chars : List ιB) (ξ : ιB → ULift.{0} (Fin 1) →₀ ℤ),
    let lineH := fun j i => localizedEquivariantChowCap (ZH)
      (characterWeightEulerFactor ZH (PB(projH,PB(pK,lines j i))) 1 (η j i))
    let lineK := fun j i => localizedEquivariantChowCap (ZK)
      (characterWeightEulerFactor ZK (PB(projK,lines j i)) 1 (η j i))
    let ψ := fun i => localizedEquivariantChernCap (ZH) (PB(projH,PB(pD,cot i))) 1
    let ψ₀ := fun i => localizedEquivariantChernCap (ZD) (PB(projD,cot i)) 1
    let node := fun i => localizedEquivariantChowCap (ZH) (chars.map fun j =>
      characterWeightEulerFactor ZH (PB(projH,PB(pD,bundles i j))) (ranks j) (ξ j)).prod
    let node₀ := fun i => localizedEquivariantChowCap (ZD) (chars.map fun j =>
      characterWeightEulerFactor ZD (PB(projD,bundles i j)) (ranks j) (ξ j)).prod
    let E := Function.extend incl node (fun _ => 1)
    req.free = unused →
    let weight := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let eu := fun (l : List Idx) (bundles : Wts(H)) (rank : Idx → ℕ) =>
      (l.map fun i => localizedEquivariantChowCap (ZH)
        (characterWeightEulerFactor ZH (PB(projH,bundles i)) (rank i) (weight i))).prod
    let W₁ := fun i => stackFiniteLocallyFree_biprod (pk B₁ i) (pd C₁ i)
    let W₀ := fun i => stackFiniteLocallyFree_biprod (pk B₀ i) (pd C₀ i)
    (∀ i x t, ((W₁ i).pullback x).rank t = r₁ i + s₁ i) ∧
    (∀ i x t, ((W₀ i).pullback x).rank t = r₀ i + s₀ i) ∧
    ∃ (nil : ∀ i, IsNilpotent (ψ i)) (units : Fin req.s → (Cap(ZH))ˣ) (mark : Fin h → Cap(ZH)),
    (∀ i, E (incl i) = node i) ∧
    (∀ i, ↑(units (incl i)) = lineH i (Fin.last (count i))) ∧
    (∀ i j, mark (ord (incl i) j) = lineH i j.castSucc) ∧
    ∀ y : Fin (n+1) → (Cap(ZK))ˣ, (∀ j, ↑(y j) = lineK j (Fin.last (count j))) →
    ∃ z : rationalChowGroup (Base(H)).X dim →+ LocalizedEquivariantChow ZH,
    (∀ (l : List Idx), l.Nodup → 0 ∉ l → list ⊆ l → ∀ V,
    let y := localizedHomogeneousChowClass ZH dim (trivialEquivariantChowLift 1 H hH hdH dim V)
    eu l W₀ (r₀+s₀) (z V) = eu l W₁ (r₁+s₁) y ∧
    (eu l (pk B₀) r₀ * eu l (pd C₀) s₀) (z V) = (eu l (pk B₁) r₁ * eu l (pd C₁) s₁) y) ∧
    ∀ (k : Fin h → ℕ) (inv : ℕ),
    let marked := (List.ofFn fun a => if σ a ∈ unused then (1 : Cap(ZH)) else mark a ^ k a).prod
    let test₀ := ((-1 : ℂ)^inv) • (scalar.comp marked.toAddMonoidHom)
    let tower : Tower req := ⟨H,hH,dim,V,ψ,E,units,fun i _ => nil i.castSucc,z,test₀⟩
    ∀ (metric : I → I → Laur)
    (table : (Fin req.s → ℕ) → Fin (n+1) → I → Laur)
    (occupied : (Fin req.s → ℕ) → Fin (n+1) → I → Laur)
    (leg : Fin req.s → ℕ → I → Laur) (last : I → Laur)
    (corr : (Fin req.s → ℕ) → (Fin (req.s+1) → I) → Laur)
    (_ : ∀ t l idx, occupied t l idx = (-1 : Laur)^(t (incl l)+1) *
      ∑ i, (-1 : Laur)^d i * metric i idx * table t l i)
    (value : (Fin req.s → ℕ) → (Fin (n+1) → I) → Laur)
    (_ : ∀ t (w : Fin (n+1) → I),
      (∏ i ∈ unused, if t i = req.k₀ i then (1 : Laur) else 0) * value t w =
      ∑ v : Fin (req.s+1) → I, (∏ l, metric (w l) (v (incl l).castSucc)) *
        (∏ i ∈ (Finset.univ.map incl)ᶜ, leg i (t i) (v i.castSucc)) *
        last (v (Fin.last req.s)) * corr t v)
    (_ : ∀ t, req.ev tup t = ((-1 : ℂ)^inv) • ∑ v : Fin (req.s+1) → I,
        (∏ l, occupied t l (v (incl l).castSucc)) *
        (∏ i ∈ (Finset.univ.map incl)ᶜ, leg i (t i) (v i.castSucc)) *
        last (v (Fin.last req.s)) * corr t v),
    (∀ t : Fin req.s → ℕ,
    let exp := Fin.snoc (α := fun _ => ℕ) t req.j
    let right := fun i => (-1 : Cap(ZK)) ^ (t (incl i)+1) * (↑(y i ^ (-(t (incl i) : ℤ) - 1)) : Cap(ZK)) *
      (List.ofFn fun pos : Fin (count i) => lineK i pos.castSucc ^ k (ord (incl i) pos)).reverse.prod
    let β₀ := (List.ofFn node₀).prod * (List.ofFn fun i => ψ₀ i ^ exp i).prod
    let op := right (Fin.last n) * (List.ofFn fun i : Fin n => right i.castSucc).reverse.prod
    let central := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
      (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β₀ cen))
    let total := fun p : Polynomial (CohomologyRing L₀) =>
      bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
        (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff (op w))
        (p.map (ordinaryCohomologyPullback ℂ rK).toRingHom)
    ∃ arm : ∀ i, Poly(K₀ i) → Laur,
    (∀ i x y, arm i (x+y) = arm i x + arm i y) ∧
    (∀ i x, arm i (x.map θ(K₀ i)) = arm i x) ∧
    (∀ e : Fin (n+1) → I,
      total ((List.ofFn B).prod * (List.ofFn fun i => φL i (e i)).reverse.prod) =
        ∏ i, arm i (A i * φK i (e i))) ∧
    (∀ i j, arm i (A i * φK i j) = (-1 : Laur)^(t (incl i)+1) * table t i j) ∧
    (∀ e, central (List.ofFn (v e)).prod = value t e)) →
    TupleInputs tower (req.ev tup) := by
  intro Pow π Y₀ irrAll lftAll iy ly L₀ U₀ R₀ D m smL smU smR a b s pa pb hr hN
    Y L R N F W T iw nw pw lw lw' sw inc i₁ i₂ hL hR hT hW x hx y hy cart ι hi reg
    X C P hX hC hP p₁ p₂ xy f hf g hg test ht c₁ c₂ Q hQ q hq l r pull coeff prQ
    H hH prH MH πH hcH dH hdH ρH hρH evH eqH prX K hK prK MK πK hcK dK hdK ρK hρK evK eqK
    prC D' hD prD MD πD hcD dD hdD ρD hρD evD eqD cmpH rH cmpK rK cmpD rD u₀ f₀ g₀
    ZH ZK ZD IX JC left right pK pD sqK sqD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀
    rk₁ rk₀ rd₁ rd₀ list nz nodup hr₁ hr₀ hs₁ hs₀ χ projH projK eK projD eD pk pd
    i₀ j₀ w cen ew et dim V u J P' G H' q₀ K₀ r₀' A B free φK φL δ ha hb w' v scalar heval
    slots ord count unused lines η hη rk bundles ranks hB cot hcot chars ξ lineH lineK
    ψ ψ₀ node node₀ E hf₀ weight eu W₁ W₀
  have data := correctedTower req tup hn H K hH hK hdH hdK pK D' hD hdD pD incl σ
    lines η hη rk bundles ranks hB cot hcot chars ξ hf₀ B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀
    rk₁ rk₀ rd₁ rd₀ list nz hr₁ hr₀ hs₁ hs₀
  refine ⟨data.1,data.2.1,?_⟩
  let nil := data.2.2.choose
  let units := data.2.2.choose_spec.choose
  let mark := data.2.2.choose_spec.choose_spec.choose
  have spec := data.2.2.choose_spec.choose_spec.choose_spec
  refine ⟨nil,units,mark,?_,?_,?_,?_⟩
  · with_reducible_and_instances exact spec.1
  · with_reducible_and_instances exact spec.2.1
  · with_reducible_and_instances exact spec.2.2.1
  intro unitK hunitK
  let z := (spec.2.2.2 unitK hunitK dim).choose
  have hz := (spec.2.2.2 unitK hunitK dim).choose_spec
  refine ⟨z,?_,?_⟩
  · with_reducible_and_instances exact hz.1
  intro k inv marked test₀ tower metric table occupied leg last corr hocc value hv raw integrate
  with_reducible_and_instances refine hz.2 k inv V scalar d metric table occupied leg last corr hocc value hv raw ?_
  intro t exp b₀ lh rkword β β₀ pair
  have arms := integrate t
  let arm := arms.choose
  have hints := arms.choose_spec
  let op := rkword (Fin.last n) * (List.ofFn fun i : Fin n => rkword i.castSucc).reverse.prod
  rw [heval]
  with_reducible_and_instances
    refine @cutPower n (req.s+1) u I _ d F₀ _ φ hφ L₀ U₀ R₀ D m smL smU smR a b s pa pb hr hN
      iw nw pw lw lw' sw inc i₁ i₂ hL hR hT hW x hx y hy cart ι hi reg
      X C P hX hC hP p₁ p₂ xy f hf g hg test ht c₁ c₂ hq coeff prQ
      H hH prH MH πH hcH dH hdH ρH hρH evH eqH prX K hK prK MK πK hcK dK hdK ρK hρK evK eqK
      prC D' hD prD MD πD hcD dD hdD ρD hρD evD eqD
      pK pD sqK sqD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ rk₁ rk₀ rd₁ rd₀ list nz i₀ j₀ (z V) w cen
      ?_ ?_ ?_ q₀ K₀ r₀' A B free ha hb
      ((List.ofFn lh).prod,op) (β,β₀) ?_ ?_ ?_ arm (fun i a => (-1 : Laur)^(t (incl i)+1) * table t i a) (value t)
      hints.1 hints.2.1 hints.2.2.1 hints.2.2.2.1 hints.2.2.2.2
  · exact (hz.1 list nodup nz (List.Subset.refl _) V).2
  · exact ew
  · exact et
  · intro U V' hU hV
    exact ⟨pair.2.1 ρH.left f₀.left ρK.left sqK U hU,pair.2.2 ρH.left g₀.left ρD.left sqD V' hV⟩
  · exact (pair.1 list).1
  · exact (pair.1 list).2
end HodgeAtoms.BigJAssembly
