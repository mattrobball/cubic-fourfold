module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_bilinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_pairing

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option backward.isDefEq.respectTransparency false

/-- The actual refined diagonal of the exterior product on scheme stacks
contracts the two polynomial tests against the target basis. -/
theorem bigJFixed_diagonalStack (Y₀ L₀ U₀ R₀ : SmoothProjectiveComplexVariety)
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
      (prod : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase)
      (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
      (_ : ι.left = schemeStackMap inc)
      (reg : IsStackRegularClosedImmersionOfCodimension N ι.left),
    let t : StackOver.Hom (schemeOverStack T) (schemeOverStack T) := 𝟙 (schemeOverStack T).toOver
    let V := StackOver.twoFibreProduct t ι
    let hV := twoFibreProduct_dmFiniteType hW hT hT ι t
    let p : StackOver.Hom V (schemeOverStack W) := StackOver.twoFibreProductSnd t ι
    ∀ (hp : IsProperMorphismDMStacks hV hW p) (i j : ℤ),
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
    ∀ (u : rationalChowGroup (schemeStack L.left) i) (v : rationalChowGroup (schemeStack R.left) j)
      (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
      ev W k (chowProperPushforward ℂ _ hV hW p hp (refinedGysin hW hT hT ι t N reg (i + j)
        ((bigJFixed_chow_product hL hR hT x y prod i j).exists.choose u v)))
        (A.map (pull l).toRingHom * B.map (pull r).toRingHom) =
      ∑ e, (-1 : ℤ)^deg e • (ev L i u (A * Polynomial.C (pull a (φ e))) *
        ev R j v (Polynomial.C (pull b (dualVectors Y₀ φ e)) * B)) := by
  intro Y L R N F W T wi wn wp wf wg ws inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg
    t V hV p hp i j l r k ev pull u v A B
  let : IsLocallyNoetherian L.left := LocallyOfFiniteType.isLocallyNoetherian L.hom
  let : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
  let : LocallyOfFiniteType (Y.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType Y.hom)
  let : LocallyOfFiniteType (L.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType L.hom)
  let : LocallyOfFiniteType (R.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType R.hom)
  let : IsProper l.left := inferInstanceAs (IsProper (pullback.fst a.left b.left))
  let : IsProper r.left := inferInstanceAs (IsProper (pullback.snd a.left b.left))
  let : Smooth W.hom := SmoothOfRelativeDimension.smooth F _
  let W₀ : SmoothProjectiveComplexVariety := { scheme := W.left, structureMap := W.hom }
  let : SmoothOfRelativeDimension (D+m) W₀.over.hom := ws
  have hdim : F + N = D + (N + m) := by unfold F; omega
  obtain ⟨M,hM,hz⟩ := bigJFixed_diagonal_bilinear Y L R a b N D (N+m) F hN hdim
    inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg hp i j
  have hh := bigJFixed_diagonalPairing Y₀ L₀ U₀ R₀ W₀ D m a b s l r hr
    (IsPullback.of_hasPullback _ _) i j φ deg hφ M hz
    ((chowGroupSchemeStackHom ℂ L.left i).toIntLinearMap.baseChange ℚ u)
    ((chowGroupSchemeStackHom ℂ R.left j).toIntLinearMap.baseChange ℚ v) A B
  erw [hM u v] at hh
  exact hh

end HodgeAtoms
