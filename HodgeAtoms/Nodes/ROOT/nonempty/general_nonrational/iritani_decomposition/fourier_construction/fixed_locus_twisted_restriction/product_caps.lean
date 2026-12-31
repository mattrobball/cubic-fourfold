module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_polynomial_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_cap_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.matched_image.push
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

/-- Compatible Chern operators on the factors preserve multiplicativity of
localized polynomial evaluations on exterior products. -/
theorem bigJFixed_product_caps (L₀ R₀ : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L₀.over.hom] [SmoothOfRelativeDimension E R₀.over.hom] :
    let L := L₀.over
    let R := R₀.over
    letI : IsLocallyNoetherian L.left := LocallyOfFiniteType.isLocallyNoetherian L.hom
    letI : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
    letI : LocallyOfFiniteType (L.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType L.hom)
    letI : LocallyOfFiniteType (R.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType R.hom)
    let T : Over S₀ := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
    ∀ [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
      [LocallyOfFiniteType T.hom] [LocallyOfFiniteType (T.left ↘ S₀)]
      [SmoothOfRelativeDimension (D+E) T.hom]
      (hL : IsSeparatedDMFiniteType (schemeOverStack L))
      (hR : IsSeparatedDMFiniteType (schemeOverStack R))
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (x : StackOver.Hom (schemeOverStack T) (schemeOverStack L))
      (_ : x.left = schemeStackMap (pullback.fst L.hom R.hom))
      (y : StackOver.Hom (schemeOverStack T) (schemeOverStack R))
      (_ : y.left = schemeStackMap (pullback.snd L.hom R.hom))
      (_prod : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase),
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
    let l : T ⟶ L := Over.homMk (pullback.fst L.hom R.hom) rfl
    let r : T ⟶ R := Over.homMk (pullback.snd L.hom R.hom) pullback.condition.symm
    let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
        ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    ∀ (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (_ : dmFiniteTypeProperStacks.IsProperStack P)
      (H : FppfSliceStack S₀) (hH : IsSeparatedDMFiniteType (Base(H)))
      (prH : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      {MH : Over (AlgSpace.ofScheme.obj S₀)} (πH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace MH))
      (hcH : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 MH.left πH.left)
      {dH : _} (hdH : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) dH)
      (ρH : StackOver.Hom P (Base(H))) (hρH : IsProperMorphismDMStacks hP hH ρH)
      (evH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj T)))
      (_ : ∀ x, (test.left.app ⟨op S₀⟩).toFunctor.obj x =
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
      ∀ (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
      let tH := (A.map (pull l).toRingHom * B.map (pull r).toRingHom).map
        (ordinaryCohomologyPullback ℂ rH).toRingHom
      let tK := A.map (ordinaryCohomologyPullback ℂ rK).toRingHom
      let tD := B.map (ordinaryCohomologyPullback ℂ rD).toRingHom
      ∀ α ∈ U, ∀ β ∈ V, ∀ i j,
        bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
          (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff
            (α.1 (β.1 (matchLift i j)))) tH =
          bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
            (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff (α.2 (left i))) tK *
           bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
            (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β.2 (right j))) tD := by
  intro L R T ti tn tp tf tg ts hL hR hT x hx y hy prod
    X C P hX hC hP p₁ p₂ xy f hf g hg test htest c₁ c₂ l r pull coeff
    prP H hH prH MH πH hcH dH hdH ρH hρH evH heH
    prX K hK prK MK πK hcK dK hdK ρK hρK evK heK
    prC D' hD prD MD πD hcD dD hdD ρD hρD evD heD
    cmpH rH cmpK rK cmpD rD f₀ g₀ ZH ZK ZD IX JC left right matchLift
  obtain ⟨U,V,hU,hV,h⟩ := Stack.bigJFixed_product_cap_pairing hX hC hP p₁ p₂ xy
    H K D' hH hK hD hdH hdK hdD ρK hρK ρD hρD ρH hρH
  refine ⟨U,V,hU,hV,?_⟩
  intro A B tH tK tD
  let : Module Λ Laur := Module.compHom Laur coeff
  intro α hα β hβ i j
  obtain ⟨t,ht⟩ := bigJFixed_localizedTest H hH prH πH hcH coeff tH
  obtain ⟨a,ha⟩ := bigJFixed_localizedTest K hK prK πK hcK coeff tK
  obtain ⟨b,hb⟩ := bigJFixed_localizedTest D' hD prD πD hcD coeff tD
  let mul : Laur →ₗ[Λ] Laur →ₗ[Λ] Laur := LinearMap.mk₂ Λ (· * ·)
    add_mul (fun c x y => mul_assoc (coeff c) x y) mul_add
    (fun c x y => mul_left_comm x (coeff c) y)
  let w := (mul.comp a).compl₂ b
  rw [← ht, ← ha, ← hb]
  refine h t w ?_ α hα β hβ i j
  intro i j
  change t _ = a _ * b _
  rw [ht, ha, hb]
  let : IsLocallyNoetherian L.left := LocallyOfFiniteType.isLocallyNoetherian L.hom
  let : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
  let : LocallyOfFiniteType (L.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType L.hom)
  let : LocallyOfFiniteType (R.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType R.hom)
  refine (bigJFixed_projective_evaluation H hH prH πH hcH coeff hdH hP prP ρH hρH T hT test htest
    (A.map (pull l).toRingHom * B.map (pull r).toRingHom) evH heH (i.1+j.1)
    ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i.1 j.1).exists.choose i.2 j.2)).trans ?_
  have im := trrProduct_push hL hR hX hC hT hP x y p₁ p₂ prod xy f g test c₁ c₂ hf hg htest i.1 j.1 i.2 j.2
  let ev := fun (X : Over S₀) [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left]
        [IsProjective X.hom] [LocallyOfFiniteType (X.left ↘ S₀)] (n : ℤ)
        (v : rationalChowGroup (schemeStack X.left) n) =>
      bigJFixed_componentScalar (TopCat.of (ComplexPoint X)) (DirectSum.lmap (fun m : ℕ =>
        TensorProduct.mk ℚ Laur (Singular.Homology ℚ (TopCat.of (ComplexPoint X)) m : Type) 1)
        (projectiveCycleClassTotal X n ((chowGroupSchemeStackHom ℂ X.left n).toIntLinearMap.baseChange ℚ v)))
  refine (congrArg (fun z => ev T (i.1+j.1) z (A.map (pull l).toRingHom * B.map (pull r).toRingHom)) im).trans ?_
  refine (bigJFixed_product_stack_pairing L₀ R₀ D E hL hR hT x hx y hy prod i.1 j.1
    (chowProperPushforward ℂ i.1 hX hL f hf i.2) (chowProperPushforward ℂ j.1 hC hR g hg j.2) A B).trans ?_
  exact congrArg₂ (· * ·)
    (bigJFixed_projective_evaluation K hK prK πK hcK coeff hdK hX prX ρK hρK L hL f hf A evK heK i.1 i.2).symm
    (bigJFixed_projective_evaluation D' hD prD πD hcD coeff hdD hC prC ρD hρD R hR g hg B evD heD j.1 j.2).symm

end HodgeAtoms
