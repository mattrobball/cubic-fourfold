module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_bilinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_stack

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.matched_image.push
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option backward.isDefEq.respectTransparency false

/-- The refined matching product of two stack cycles contracts after
proper evaluation to smooth projective targets. -/
theorem bigJFixed_diagonal_image (Y₀ L₀ U₀ R₀ : SmoothProjectiveComplexVariety)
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
      (f : StackOver.Hom X (schemeOverStack L)) (hf : IsProperMorphismDMStacks hX hL f)
      (g : StackOver.Hom C (schemeOverStack R)) (hg : IsProperMorphismDMStacks hC hR g)
      (test : StackOver.Hom P (schemeOverStack T)) (_ : IsProperMorphismDMStacks hP hT test)
      (_ : (test.left ≫ x.left : P.X.toSchPseudofunctor ⟶ (schemeStack L.left).toSchPseudofunctor) ≅
        p₁.left ≫ f.left)
      (_ : (test.left ≫ y.left : P.X.toSchPseudofunctor ⟶ (schemeStack R.left).toSchPseudofunctor) ≅
        p₂.left ≫ g.left),
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let q : StackOver.Hom Q (schemeOverStack W) := StackOver.twoFibreProductSnd test ι
    ∀ (hq : IsProperMorphismDMStacks hQ hW q) (i j : ℤ),
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    let k := i + j - (N : ℤ)
    let ev := fun (X : Over S₀) [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left]
        [IsProjective X.hom] [LocallyOfFiniteType (X.left ↘ S₀)] (n : ℤ)
        (v : rationalChowGroup (schemeStack X.left) n) =>
      bigJFixed_componentScalar (TopCat.of (ComplexPoint X)) (DirectSum.lmap (fun m : ℕ =>
        TensorProduct.mk ℚ Laur (Singular.Homology ℚ (TopCat.of (ComplexPoint X)) m : Type) 1)
        (projectiveCycleClassTotal X n ((chowGroupSchemeStackHom ℂ X.left n).toIntLinearMap.baseChange ℚ v)))
    let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
        ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    ∀ (u : rationalChowGroup X.X i) (v : rationalChowGroup C.X j)
      (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
      ev W k (chowProperPushforward ℂ _ hQ hW q hq (refinedGysin hW hT hP ι test N reg (i + j)
        ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i j).exists.choose u v)))
        (A.map (pull l).toRingHom * B.map (pull r).toRingHom) =
      ∑ e, (-1 : ℤ)^deg e • (ev L i (chowProperPushforward ℂ i hX hL f hf u)
        (A * Polynomial.C (pull a (φ e))) * ev R j (chowProperPushforward ℂ j hC hR g hg v)
          (Polynomial.C (pull b (dualVectors Y₀ φ e)) * B)) := by
  intro Y L R N F W T wi wn wp wf wg ws inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg
    X C P hX hC hP p₁ p₂ xy f hf g hg test htest c₁ c₂ Q hQ q hq i j l r k ev pull u v A B
  let t : StackOver.Hom (schemeOverStack T) (schemeOverStack T) := 𝟙 (schemeOverStack T).toOver
  have ht : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hT ι t) hW
      (StackOver.twoFibreProductSnd t ι) :=
    isProperMorphismDMStacks_of_isTwoCartesian hT hT
      (twoFibreProduct_dmFiniteType hW hT hT ι t) hW (p := t) (dmStackProperIdentity _ hT) (g := ι)
      (g' := StackOver.twoFibreProductFst t ι) (isTwoCartesian_swap (isTwoCartesian_snd_fst t.left ι.left))
  have mono : Mono inc := ⟨fun g h w => pullback.hom_ext
    (by rw [← h₁, ← Category.assoc, w, Category.assoc])
    (by rw [← h₂, ← Category.assoc, w, Category.assoc])⟩
  have gy := trrGysin_push hW hT hP inc ι hι N reg test htest hq ht (i+j)
    ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i j).exists.choose u v)
  have im := trrProduct_push hL hR hX hC hT hP x y p₁ p₂ prod xy f g test c₁ c₂ hf hg htest i j u v
  rw [im] at gy
  refine (congrArg (fun z => ev W k z (A.map (pull l).toRingHom * B.map (pull r).toRingHom)) gy).trans ?_
  exact bigJFixed_diagonalStack Y₀ L₀ U₀ R₀ D m a b s hr hN φ deg hφ inc h₁ h₂ hL hR hT hW
    x hx y hy prod ι hι reg ht i j _ _ A B

end HodgeAtoms
