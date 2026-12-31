module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_exterior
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
set_option backward.isDefEq.respectTransparency false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B

/-- Exterior evaluation of two corrected descendant cycles, with the
output evaluation and product projections retained for the next step. -/
theorem bigJFixed_product_corrected (L₀ R₀ : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L₀.over.hom] [SmoothOfRelativeDimension E R₀.over.hom] :
    let L := L₀.over
    let R := R₀.over
    ∀ {X C P : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
      (hC : IsSeparatedDMFiniteType C) (hP : IsSeparatedDMFiniteType P)
      (p₁ : StackOver.Hom P X) (p₂ : StackOver.Hom P C)
      (xy : IsTwoCartesian p₁.left p₂.left X.toBase C.toBase)
      (f : StackOver.Hom X (schemeOverStack L)) (g : StackOver.Hom C (schemeOverStack R))
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (_ : dmFiniteTypeProperStacks.IsProperStack P)
      (H : FppfSliceStack S₀) (hH : IsSeparatedDMFiniteType (Base(H)))
      (prH : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      {MH : Over (AlgSpace.ofScheme.obj S₀)} (πH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace MH))
      (hcH : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 MH.left πH.left)
      {dH : _} (hdH : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) dH)
      (ρH : StackOver.Hom P (Base(H))) (hρH : IsProperMorphismDMStacks hP hH ρH)
      (_ : ρH.left.IsFiberwiseEquiv)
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
    ∃ (T₀ : SmoothProjectiveComplexVariety) (l : T₀.over ⟶ L) (r : T₀.over ⟶ R)
      (test : StackOver.Hom P (schemeOverStack T₀.over))
      (evH : StackOver.Hom (Base(H)) (schemeOverStack T₀.over)),
      SmoothOfRelativeDimension (D+E) T₀.over.hom ∧ IsPullback l.left r.left L.hom R.hom ∧
      (∀ z, (test.left.app ⟨op S₀⟩).toFunctor.obj z =
        (evH.left.app ⟨op S₀⟩).toFunctor.obj ((ρH.left.app ⟨op S₀⟩).toFunctor.obj z)) ∧
      (∀ z, let t := ((evH.left.app ⟨op S₀⟩).toFunctor.obj
          ((ρH.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as
        t ≫ l.left = ((f.left.app ⟨op S₀⟩).toFunctor.obj ((p₁.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as ∧
        t ≫ r.left = ((g.left.app ⟨op S₀⟩).toFunctor.obj ((p₂.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as) ∧
      (∀ V z, let t := ((test.left.app V).toFunctor.obj z).down.as
        t ≫ l.left = ((f.left.app V).toFunctor.obj ((p₁.left.app V).toFunctor.obj z)).down.as ∧
        t ≫ r.left = ((g.left.app V).toFunctor.obj ((p₂.left.app V).toFunctor.obj z)).down.as) ∧
    let T := T₀.over
    let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
        ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    let cmpH := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap T (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id T)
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
    let f₀ := p₁
    let g₀ := p₂
    let ZH := trivialEquivariantDMStack H hH 1
    let ZK := trivialEquivariantDMStack K hK 1
    let ZD := trivialEquivariantDMStack D' hD 1
    let IX := Σ i, rationalChowGroup X.X i
    let JC := Σ j, rationalChowGroup C.X j
    let left := fun i : IX => localizedHomogeneousChowClass ZK i.1
      (trivialEquivariantChowLift 1 K hK hdK i.1 (chowProperPushforward ℂ i.1 hX hK ρK hρK i.2))
    let right := fun j : JC => localizedHomogeneousChowClass ZD j.1
      (trivialEquivariantChowLift 1 D' hD hdD j.1 (chowProperPushforward ℂ j.1 hC hD ρD hρD j.2))
    let matchLift := fun (i : IX) (j : JC) => localizedHomogeneousChowClass ZH (i.1+j.1)
      (trivialEquivariantChowLift 1 H hH hdH _ (chowProperPushforward ℂ _ hP hH ρH hρH
        ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i.1 j.1).exists.choose i.2 j.2)))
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
      ∀ (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
      let tH := (A.map (pull l).toRingHom * B.map (pull r).toRingHom).map
        (ordinaryCohomologyPullback ℂ rH).toRingHom
      let tK := A.map (ordinaryCohomologyPullback ℂ rK).toRingHom
      let tD := B.map (ordinaryCohomologyPullback ℂ rD).toRingHom
      bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
        (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff
          (α.1 (β.1 z))) tH =
        bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
          (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff (α.2 w)) tK *
         bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
          (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β.2 t)) tD := by
  intro L R X C P hX hC hP p₁ p₂ xy f g coeff
    prP H hH prH MH πH hcH dH hdH ρH hρH eqvH
    prX K hK prK MK πK hcK dK hdK ρK hρK evK heK
    prC D' hD prD MD πD hcD dD hdD ρD hρD evD heD
  obtain ⟨T₀,l,r,test,evH,ts,sq,heH,pts,ptsAll,U,V,hU,hV,h⟩ :=
    bigJFixed_product_cut_all L₀ R₀ D E hX hC hP p₁ p₂ xy f g coeff
      prP H hH prH πH hcH hdH ρH hρH eqvH prX K hK prK πK hcK hdK ρK hρK evK heK
      prC D' hD prD πD hcD hdD ρD hρD evD heD
  refine ⟨T₀,l,r,test,evH,ts,sq,heH,pts,ptsAll,U,V,hU,hV,?_⟩
  intro pK pD cpK cpD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ hB₁ hB₀ hC₁ hC₀ list hlist
    χ projH eH projK eK projD eD pk pd i j z w t hz hw ht α hα β hβ hd₀ hd₁ A B
  obtain ⟨a,ha,b,hb,eq₁,eq₂,eq₃⟩ := bigJFixed_corrected_exterior p₁ p₂ H K D' hH hK hD
    hdH hdK hdD ρH ρK ρD U V hU hV pK pD cpK cpD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀
    hB₁ hB₀ hC₁ hC₀ list hlist _ z _ w _ t hz hw ht α hα β hβ hd₀ hd₁
  intro tH tK tD
  rw [← eq₁,← eq₂,← eq₃]
  exact h A B a ha b hb i j
end HodgeAtoms
