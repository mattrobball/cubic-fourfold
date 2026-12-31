module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_caps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_insert
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.polynomial_pull_parity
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
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom

/-- Evaluate a capped diagonal at any slot, retaining the two surrounding
words in their original order on the tail. -/
theorem bigJFixed_diagonal_interior (Y₀ L₀ U₀ R₀ : SmoothProjectiveComplexVariety)
    (D m : ℕ) [SmoothOfRelativeDimension D L₀.over.hom] [SmoothOfRelativeDimension m U₀.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y₀.over.left + m) R₀.over.hom]
    (a : L₀.over ⟶ Y₀.over) (b : R₀.over ⟶ Y₀.over) (s : R₀.over ⟶ U₀.over)
    [IsProper a.left] [IsProper b.left]
    (hr : IsPullback b.left s.left Y₀.over.hom U₀.over.hom)
    (hN : Stacks.AlgebraicGeometry.RelativeDimension Y₀.over.hom (TopologicalSpace.dim Y₀.over.left))
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing Y₀)) (deg : I → ℕ)
    (hφ : ∀ e, φ e ∈ DirectSum.summand ℂ (cohomologyPart Y₀) (deg e)) :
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
      ∀ (A : Polynomial (CohomologyRing L₀)) (d : ℕ),
      A.map θ(ComplexPoint L) = (-1 : ℂ)^d • A →
      ∀ (p q' : Polynomial (CohomologyRing R₀)),
      let tH := (p.map (pull r).toRingHom * A.map (pull l).toRingHom * q'.map (pull r).toRingHom).map
        (ordinaryCohomologyPullback ℂ rH).toRingHom
      let tK := fun e => (A * Polynomial.C (pull a (φ e))).map (ordinaryCohomologyPullback ℂ rK).toRingHom
      let tD := fun e => (p * Polynomial.C (pull b (dualVectors Y₀ φ e)) * q').map
        (ordinaryCohomologyPullback ℂ rD).toRingHom
      ∀ α ∈ U, ∀ β ∈ V, ∀ i j,
        bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
          (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff
            (α.1 (β.1 (matchLift i j)))) tH =
        ∑ e, (-1 : ℤ)^deg e •
          (bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
            (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff (α.2 (left i))) (tK e) *
           bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
            (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β.2 (right j))) (tD e)) := by
  intro Y L R N F W T wi wn wp wf wg ws inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg
    X C P hX hC hP p₁ p₂ xy f hf g hg test htest c₁ c₂ Q hQ q hq l r pull coeff
    prQ H hH prH MH πH hcH dH hdH ρH hρH evH heH
    prX K hK prK MK πK hcK dK hdK ρK hρK evK heK
    prC D' hD prD MD πD hcD dD hdD ρD hρD evD heD
    cmpH rH cmpK rK cmpD rD u₀ f₀ g₀ ZH ZK ZD IX JC left right matchLift
  obtain ⟨U,V,hU,hV,h⟩ := bigJFixed_diagonal_caps Y₀ L₀ U₀ R₀ D m a b s hr hN φ deg hφ
    inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg hX hC hP p₁ p₂ xy f hf g hg test htest c₁ c₂ hq coeff
    prQ H hH prH πH hcH hdH ρH hρH evH heH
    prX K hK prK πK hcK hdK ρK hρK evK heK
    prC D' hD prD πD hcD hdD ρD hρD evD heD
  refine ⟨U,V,hU,hV,?_⟩
  intro A d ha p q' tH tK tD α haU β hbV i j
  let θY : CohomologyRing Y₀ →ₗ[ℂ] CohomologyRing Y₀ :=
    (ordinaryCohomologyParity (ComplexPoint Y)).toLinearMap
  have hθ : ∀ n, ∀ z ∈ DirectSum.summand ℂ (cohomologyPart Y₀) n,
      θY z = (-1 : ℂ)^n • z := by
    intro n z hz
    rw [DirectSum.summand_def] at hz
    obtain ⟨w,rfl⟩ := hz
    exact ordinaryCohomologyParity_of (ComplexPoint Y) n w
  have hc {Z : Type} [TopologicalSpace Z] (g : C(Z, ComplexPoint Y)) (z : CohomologyRing Y₀)
      (n : ℕ) (hz : θY z = (-1 : ℂ)^n • z) :
      (Polynomial.C (ordinaryCohomologyPullback ℂ g z)).map θ(Z) =
        (-1 : ℂ)^n • Polynomial.C (ordinaryCohomologyPullback ℂ g z) := by
    have h0 : (Polynomial.C z).map θ(ComplexPoint Y) = (-1 : ℂ)^n • Polynomial.C z := by
      rw [Polynomial.map_C, show θ(ComplexPoint Y) z = _ from hz]
      rcases Nat.even_or_odd n with hn | hn
      · rw [hn.neg_one_pow,one_smul,one_smul]
      · rw [hn.neg_one_pow,neg_one_smul,neg_one_smul,map_neg]
    have hh := (bigJFixed_polynomial_pull_parity g _).2 n h0
    rw [Polynomial.map_C] at hh
    exact hh
  let J := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
    (Polynomial.mapRingHom (pull r).toRingHom)
  let G := Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rD).toRingHom
  let ev := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
    (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff (α.1 (β.1 (matchLift i j))))
  let tail := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
    (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β.2 (right j)))
  have diag := bigJFixed_diagonal_insert K hK prK πK hcK coeff (α.2 (left i))
    (complexAlgebraicSpaceRealization.obj MH) (complexAlgebraicSpaceRealization.obj MD)
    (TopCat.of (ComplexPoint R)) deg d
    (A.map (ordinaryCohomologyPullback ℂ rK).toRingHom)
    ((A.map (pull l).toRingHom).map (ordinaryCohomologyPullback ℂ rH).toRingHom)
    (fun e => (Polynomial.C (pull a (φ e))).map (ordinaryCohomologyPullback ℂ rK).toRingHom)
    (fun e => G (Polynomial.C (pull b (dualVectors Y₀ φ e)))) J G ev tail
    ((bigJFixed_polynomial_pull_parity rK A).2 d ha)
    ((bigJFixed_polynomial_pull_parity rH _).2 d
      ((bigJFixed_polynomial_pull_parity (complexAnalytification.map l).hom A).2 d ha))
    (fun e => (bigJFixed_polynomial_pull_parity rK _).2 _
      (hc (complexAnalytification.map a).hom _ _ (hθ _ _ (hφ e))))
    (fun e => (bigJFixed_polynomial_pull_parity rD _).2 _
      (hc (complexAnalytification.map b).hom _ _ (QRR.dualVectors_parity hθ φ deg hφ e)))
    (fun w => (congrArg (fun z => Polynomial.map (ordinaryCohomologyPullback ℂ rH).toRingHom z)
      (bigJFixed_polynomial_pull_parity (complexAnalytification.map r).hom w).1).trans
        (bigJFixed_polynomial_pull_parity rH _).1)
    (fun w => (bigJFixed_polynomial_pull_parity rD w).1)
  have step := fun w => h A w α haU β hbV i j
  simp only [tH, tK, tD, Polynomial.map_mul] at step ⊢
  exact diag step p q'

end HodgeAtoms
