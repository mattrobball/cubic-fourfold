module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_corrected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_words
public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms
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


set_option backward.isDefEq.respectTransparency false
local notation "Poly(" X ")" => Polynomial (OrdinaryCohomologyRing X ℂ)
local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom
local notation "gr(" X "," d ")" => DirectSum.summand ℂ (cohomologyPart X) d

/-- Evaluate the corrected simultaneous matching cycle against a marked
word by a single diagonal over the power. Each dual is placed at the
occupied central slot of the corresponding arm. -/
theorem bigJFixed_power_value (F₀ : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F₀))
    (d : I → ℕ) (hφ : ∀ i, φ i ∈ gr(F₀,d i)) :
    let Pow : ℕ → SmoothProjectiveComplexVariety := fun k =>
      @SmoothProjectiveComplexVariety.mk (schemePower F₀.over k).left
        (schemePower_projective_integral F₀ k).1 (schemePower F₀.over k).hom
        (by
          have := schemePower_smoothOfRelativeDimension F₀.over (TopologicalSpace.dim F₀.over.left) k
          exact SmoothOfRelativeDimension.smooth (k * TopologicalSpace.dim F₀.over.left) _)
        (schemePower_projective_integral F₀ k).2.2.1
    let π := fun k (i : Fin k) => (Over.homMk (WidePullback.π (fun _ : Fin k => F₀.over.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F₀.over k ⟶ F₀.over)
    ∀ n : ℕ, let Y₀ := Pow (n+1)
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
    let matchLift := fun (i : IX) (j : JC) => localizedHomogeneousChowClass ZH (i.1+j.1-N)
      (trivialEquivariantChowLift 1 H hH hdH _ (chowProperPushforward ℂ _ hQ hH ρH hρH
        (refinedGysin hW hT hP ι test N reg (i.1+j.1)
          ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i.1 j.1).exists.choose i.2 j.2))))
    ∃ (U : Subalgebra Λ (Cap(ZH) × Cap(ZK))) (V : Subalgebra Λ (Cap(ZH) × Cap(ZD))),
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(K)).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f₀.left
            (stackFiniteLocallyFree_pullback ρK.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
         localizedEquivariantChernCap ZK (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp K dK hdK).left G) k) ∈ U) ∧
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(D')).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g₀.left
            (stackFiniteLocallyFree_pullback ρD.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
         localizedEquivariantChernCap ZD (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp D' dD hdD).left G) k) ∈ V) ∧
    ∀ (pK : StackInGroupoids.Hom (Base(H)).X (Base(K)).X)
      (pD : StackInGroupoids.Hom (Base(H)).X (Base(D')).X),
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρH.left.vcomp pK) (f₀.left.vcomp ρK.left)) →
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρH.left.vcomp pD) (g₀.left.vcomp ρD.left)) →
    ∀ (B₁ B₀ : Wts(K)) (C₁ C₀ : Wts(D')) (r₁ r₀ s₁ s₀ : Idx → ℕ),
    (∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = r₁ i) →
    (∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = r₀ i) →
    (∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = s₁ i) →
    (∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = s₀ i) →
    ∀ list : List Idx, 0 ∉ list →
    let χ := fun i : Idx =>
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let projH := (trivialActionQuotientProjection Tgrp H dH hdH).left
    let eH := fun (B : Wts(H)) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap ZH
        (characterWeightEulerFactor ZH (PB(projH, B i)) (ρ i) (χ i))).prod
    let projK := (trivialActionQuotientProjection Tgrp K dK hdK).left
    let eK := fun (B : Wts(K)) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap ZK
        (characterWeightEulerFactor ZK (PB(projK, B i)) (ρ i) (χ i))).prod
    let projD := (trivialActionQuotientProjection Tgrp D' dD hdD).left
    let eD := fun (B : Wts(D')) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap ZD
        (characterWeightEulerFactor ZD (PB(projD, B i)) (ρ i) (χ i))).prod
    let pk := fun (B : Wts(K)) i => PB(pK,B i)
    let pd := fun (C : Wts(D')) i => PB(pD,C i)
    ∀ (i : IX) (j : JC) (z : LocalizedEquivariantChow ZH)
      (w : LocalizedEquivariantChow ZK) (t : LocalizedEquivariantChow ZD),
    (eH (pk B₀) r₀ * eH (pd C₀) s₀) z = (eH (pk B₁) r₁ * eH (pd C₁) s₁) (matchLift i j) →
    eK B₀ r₀ w = eK B₁ r₁ (left i) → eD C₀ s₀ t = eD C₁ s₁ (right j) →
    ∀ α ∈ U, ∀ β ∈ V,
    Commute β.1 (eH (pk B₀) r₀) → Commute β.1 (eH (pk B₁) r₁) →
    let J := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
      (Polynomial.mapRingHom (pull l).toRingHom)
    let P' := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
      (Polynomial.mapRingHom (pull r).toRingHom)
    let G := Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rD).toRingHom
    let eval := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
      (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff (α.1 (β.1 z)))
    let central := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
      (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β.2 t))
    let total := fun p : Polynomial (CohomologyRing L₀) =>
      bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
        (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff (α.2 w))
        (p.map (ordinaryCohomologyPullback ℂ rK).toRingHom)
    let H' := complexAlgebraicSpaceRealization.obj MH
    let D₀ := complexAlgebraicSpaceRealization.obj MD
    ∀ {slots : ℕ} (u : Fin (n+1) ↪ Fin slots) (q₀ : Fin (n+1) → ℕ)
      (K₀ : Fin (n+1) → TopCat.{0}) (r₀' : ∀ i, C(K₀ i,ComplexPoint F₀.over))
      (A : ∀ i, Poly(K₀ i)) (B : Fin (n+1) → Polynomial (CohomologyRing L₀))
      (free : Fin slots → Polynomial (CohomologyRing R₀)) (w' : Fin slots → Poly(H'))
      (v : (Fin (n+1) → I) → Fin slots → Poly(D₀)) (arm : ∀ i, Poly(K₀ i) → Laur),
    let φK := fun i j => Polynomial.C (ordinaryCohomologyPullback ℂ (r₀' i) (φ j))
    let φL := fun i j => Polynomial.C (pull a (pull (π (n+1) i) (φ j)))
    let δ := fun i j => G (Polynomial.C (pull b (pull (π (n+1) i) (dualVectors F₀ φ j))))
    (∀ i, (A i).map θ(K₀ i) = (-1 : ℂ)^q₀ i • A i) →
    (∀ i, (B i).map θ(ComplexPoint L) = (-1 : ℂ)^q₀ i • B i) →
    (∀ i, w' (u i) = J (B i)) → (∀ e i, v e (u i) = δ i (e i)) →
    (∀ j, j ∉ Set.range u → w' j = P' (free j)) →
    (∀ e j, j ∉ Set.range u → v e j = G (free j)) →
    (∀ i x y, arm i (x+y) = arm i x + arm i y) →
    (∀ i x, arm i (x.map θ(K₀ i)) = arm i x) →
    (∀ e : Fin (n+1) → I,
      total ((List.ofFn B).prod * (List.ofFn fun i => φL i (e i)).reverse.prod) =
        ∏ i, arm i (A i * φK i (e i))) →
    eval (List.ofFn w').prod = ∑ e : Fin (n+1) → I, (-1 : ℤ)^(∑ i, d (e i)) •
      ((∏ i, arm i (A i * φK i (e i))) * central (List.ofFn (v e)).prod) := by
  intro Pow π n Y₀ irrAll lftAll irr lft L₀ U₀ R₀ D m _ _ _ a b s _ _ hr hN
    Y L R N F W T wi wn wp wf wg ws inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg
    X C P hX hC hP p₁ p₂ xy f hf g hg test htest c₁ c₂ Q hQ q hq l r pull coeff
    prQ H hH prH MH πH hcH dH hdH ρH hρH evH heH
    prX K hK prK MK πK hcK dK hdK ρK hρK evK heK
    prC D' hD prD MD πD hcD dD hdD ρD hρD evD heD
    cmpH rH cmpK rK cmpD rD u₀ f₀ g₀ ZH ZK ZD IX JC left right matchLift
  obtain ⟨c,hc,words⟩ := bigJFixed_power_words F₀ φ d hφ n
  obtain ⟨U,V,hU,hV,h⟩ := bigJFixed_diagonal_corrected Y₀ L₀ U₀ R₀ D m a b s hr hN
    c (fun e => ∑ i, d (e i)) hc
    inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg hX hC hP p₁ p₂ xy f hf g hg test htest c₁ c₂
    hq coeff prQ H hH prH πH hcH hdH ρH hρH evH heH
    prX K hK prK πK hcK hdK ρK hρK evK heK prC D' hD prD πD hcD hdD ρD hρD evD heD
  refine ⟨U,V,hU,hV,?_⟩
  intro pK pD cpK cpD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ hB₁ hB₀ hC₁ hC₀ list hlist
    χ projH eH projK eK projD eD pk pd i j z w t hz hw ht α hα β hβ hd₀ hd₁
    J P' G eval central total H' D₀ slots u q₀ K₀ r₀' A B free w' v arm φK φL δ
    ha hb hw' hv hwf hvf add even mult
  refine words L₀ R₀ a b u q₀ H' D₀ K₀ r₀' J P' G A B free w' v eval arm central total
    ?_ (fun p => (bigJFixed_polynomial_pull_parity rD p).1) ha ?_ hw' hv hwf hvf add even mult ?_
  · intro p
    exact (congrArg (fun z => Polynomial.map (ordinaryCohomologyPullback ℂ rH).toRingHom z)
      (bigJFixed_polynomial_pull_parity (complexAnalytification.map r).hom p).1).trans
      (bigJFixed_polynomial_pull_parity rH _).1
  · intro o
    exact (bigJFixed_polynomial_pull_parity rH _).2 _
      ((bigJFixed_polynomial_pull_parity (complexAnalytification.map l).hom _).2 _ (hb o))
  · intro p
    have eq := h pK pD cpK cpD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ hB₁ hB₀ hC₁ hC₀ list hlist
      i j z w t hz hw ht α hα β hβ hd₀ hd₁ (List.ofFn B).prod p
    change eval ((((List.ofFn B).prod.map (pull l).toRingHom).map (ordinaryCohomologyPullback ℂ rH).toRingHom) *
      ((p.map (pull r).toRingHom).map (ordinaryCohomologyPullback ℂ rH).toRingHom)) = _
    rw [← Polynomial.map_mul]
    exact eq
end HodgeAtoms
