module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_image

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.matched_image.push
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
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

/-- Coarse evaluation on the lift of a refined matching product contracts
the two lifted evaluations by the signed diagonal. -/
theorem bigJFixed_diagonal_lift (Y₀ L₀ U₀ R₀ : SmoothProjectiveComplexVariety)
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
    ∀ (_ : IsProperMorphismDMStacks hQ hW q) (i j : ℤ),
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    let k := i + j - (N : ℤ)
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
    let tH := fun (n : ℤ) (y : rationalChowGroup Q.X n)
        (w : Polynomial (OrdinaryCohomologyRing (ComplexPoint W) ℂ)) =>
      bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
        (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff
          (localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) n
            (trivialEquivariantChowLift 1 H hH hdH n (chowProperPushforward ℂ n hQ hH ρH hρH y))))
        (w.map (ordinaryCohomologyPullback ℂ rH).toRingHom)
    let cmpK := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap L (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id L)
    let rK := cmpK.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hK πK hcK evK).val).hom
    let tK := fun (n : ℤ) (y : rationalChowGroup X.X n)
        (w : Polynomial (OrdinaryCohomologyRing (ComplexPoint L) ℂ)) =>
      bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
        (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff
          (localizedHomogeneousChowClass (trivialEquivariantDMStack K hK 1) n
            (trivialEquivariantChowLift 1 K hK hdK n (chowProperPushforward ℂ n hX hK ρK hρK y))))
        (w.map (ordinaryCohomologyPullback ℂ rK).toRingHom)
    let cmpD := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap R (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id R)
    let rD := cmpD.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hD πD hcD evD).val).hom
    let tD := fun (n : ℤ) (y : rationalChowGroup C.X n)
        (w : Polynomial (OrdinaryCohomologyRing (ComplexPoint R) ℂ)) =>
      bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
        (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff
          (localizedHomogeneousChowClass (trivialEquivariantDMStack D' hD 1) n
            (trivialEquivariantChowLift 1 D' hD hdD n (chowProperPushforward ℂ n hC hD ρD hρD y))))
        (w.map (ordinaryCohomologyPullback ℂ rD).toRingHom)
    ∀ (u : rationalChowGroup X.X i) (v : rationalChowGroup C.X j)
      (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
      tH k (refinedGysin hW hT hP ι test N reg (i + j)
        ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i j).exists.choose u v))
        (A.map (pull l).toRingHom * B.map (pull r).toRingHom) =
      ∑ e, (-1 : ℤ)^deg e • (tK i u (A * Polynomial.C (pull a (φ e))) *
        tD j v (Polynomial.C (pull b (dualVectors Y₀ φ e)) * B)) := by
  intro Y L R N F W T wi wn wp wf wg ws inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg
    X C P hX hC hP p₁ p₂ xy f hf g hg test htest c₁ c₂ Q hQ q hq i j l r k pull coeff
    prQ H hH prH MH πH hcH dH hdH ρH hρH evH heH
    prX K hK prK MK πK hcK dK hdK ρK hρK evK heK
    prC D' hD prD MD πD hcD dD hdD ρD hρD evD heD
    cmpH rH tH cmpK rK tK cmpD rD tD u v A B
  let : IsLocallyNoetherian L.left := LocallyOfFiniteType.isLocallyNoetherian L.hom
  let : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
  let : LocallyOfFiniteType (L.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType L.hom)
  let : LocallyOfFiniteType (R.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType R.hom)
  refine (bigJFixed_projective_evaluation H hH prH πH hcH coeff hdH hQ prQ ρH hρH W hW q hq
    (A.map (pull l).toRingHom * B.map (pull r).toRingHom) evH heH k _).trans ?_
  refine (bigJFixed_diagonal_image Y₀ L₀ U₀ R₀ D m a b s hr hN φ deg hφ inc h₁ h₂ hL hR hT hW
    x hx y hy prod ι hι reg hX hC hP p₁ p₂ xy f hf g hg test htest c₁ c₂ hq i j u v A B).trans ?_
  refine Finset.sum_congr rfl fun e _ => congrArg ((-1 : ℤ)^deg e • ·) (congrArg₂ (· * ·) ?_ ?_)
  · exact (bigJFixed_projective_evaluation K hK prK πK hcK coeff hdK hX prX ρK hρK L hL f hf
      (A * Polynomial.C (pull a (φ e))) evK heK i u).symm
  · exact (bigJFixed_projective_evaluation D' hD prD πD hcD coeff hdD hC prC ρD hρD R hR g hg
      (Polynomial.C (pull b (dualVectors Y₀ φ e)) * B) evD heD j v).symm

end HodgeAtoms
