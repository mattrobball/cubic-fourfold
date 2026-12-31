module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_central
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

/-- **Input of the binary class, case of no arm.** For a class on a stack with an open
part and a flat map of relative dimension zero from the open part to a stack with a theory
over the point: the data of `bigJFixed_nocut_central` exist. These are a stack `Q` with a
relative obstruction theory over a smooth base whose virtual class is the given class on a
common equivalent stack, a point of the open part, and a second theory on a stack `Z` with
its absolute theory and the retractions comparing both theories on the open part. The
field says that whatever follows from such data holds. -/
structure BigJFixedNocutInput
    {X U : StackOver S₀}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (j : StackOver.Hom U X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left)
    {κ : ℤ} (A : rationalChowGroup X.X κ)
    (hB : SmoothAlgebraicStackOfDimension pt 0) {r₁ r₀ : ℕ}
    {Y : StackOver S₀} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y pt) (l : StackOver.Hom U Y)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (F : RelativePerfectObstructionTheory (X := Y.X) (Y := schemeStack S₀) z.left hY.1 hB.1)
    (HG : BehrendFantechiConeWitness hY hB z F r₁ r₀)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0) : Prop where
  elim : ∀ goal : Prop,
    (∀ {M Q C : StackOver S₀} {c : ℤ} {s₁ s₀ : ℕ}
    (hM : IsSeparatedDMFiniteType M)
    (hQ : IsSeparatedDMFiniteType Q)
    (e : StackOver.Hom X M) (f : StackOver.Hom Q M)
    (_ee : e.left.IsFiberwiseEquiv) (_ef : f.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hM e) (hf : IsProperMorphismDMStacks hQ hM f)
    (hC : SmoothAlgebraicStackOfDimension C c) (q : StackOver.Hom Q C)
    (G : RelativePerfectObstructionTheory (X := Q.X) (Y := C.X) q.left hQ.1 hC.1)
    (J : BehrendFantechiConeWitness hQ hC q G s₁ s₀)
    (hk : κ = c + (s₀ : ℤ) - s₁)
    (_model : chowProperPushforward ℂ _ hX hM e hp (rationalChowReindex hk A) =
      chowProperPushforward ℂ _ hQ hM f hf (behrendFantechiVirtualClass hQ hC q G J))
    (_x : GeometricPoint U.X)
    (p : StackOver.Hom U pt)
    (_e₀ : (l.left ≫ z.left : U.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))

    {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (u : StackInGroupoids.Hom Z C.X) (p₀ : StackInGroupoids.Hom Z (schemeStack S₀))
    (hu : p₀ = u.vcomp C.toBase)
    (R : RelativePerfectObstructionTheory (X := Z) (Y := C.X) u hZ hC.1)
    (J₀ : RelativeDmCotangentPresentation p₀)
    (V₀ : StackCotangentTransitivityForComposite (X := Z) (B := C.X) (S := schemeStack S₀)
      u C.toBase hZ hC.1 hB.1 R.presentation (hu ▸ J₀))
    (A₀ : StableMapAbsoluteObstructionTheory (X := Z) (B := C.X) (S := schemeStack S₀)
      u C.toBase p₀ hu hZ hC.1 hB.1 R J₀ V₀)
    (_hj₀ : J₀.base = schemeStackSmoothAtlas S₀)
    {N : DerivedCategory (DifferentialStackModules Z)}
    (_hm : PerfectAmplitudeComplex Z hZ N)
    (e₁ : N ≅ A₀.homotopyFiber.fiber)
    (r : N ⟶ J₀.cotangentObject hZ hB.1)
    (_hr : HEq r (e₁.hom ≫ A₀.morphism))
    (τ : StackInGroupoids.Hom U.X Z)
    (_compat : ∀ w : StackOver.Hom U Q,
      Nonempty ((w.left ≫ f.left : U.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅
        j.left ≫ e.left) →
      representableOpenImmersion Q.X.toSchPseudofunctor U.X.toSchPseudofunctor w.left →
      ∃ (g : StackOver.Hom U C)
        (a : (w.left ≫ q.left : U.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
          g.left ≫ 𝟙 C.X.toSchPseudofunctor)
        (_ : p.left = g.left.vcomp C.toBase)
        (c₀ : (τ ≫ u : U.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅ g.left ≫ 𝟙 C.X.toSchPseudofunctor)
        (_ : (τ ≫ p₀ : U.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
          (g.left.vcomp C.toBase) ≫ 𝟙 (schemeStack S₀).toSchPseudofunctor),
      let W := dmStackDerivedPullback (X := Q.X) (X' := U.X) w.left hQ.1 hU.1
      let L := dmStackDerivedPullback (X := Y.X) (X' := U.X) l.left hY.1 hU.1
      let H := dmStackDerivedPullback (X := Z) (X' := U.X) τ hZ hU.1
      let o := H.map (e₁.hom ≫ A₀.homotopyFiber.inclusion)
      let b := H.map R.morphism ≫ H.map V₀.transitivity
      ∃ (P : Retract (L.obj (DerivedCategory.Q.obj F.resolution)) (H.obj N))
        (D : Retract (W.obj (DerivedCategory.Q.obj G.resolution)) (H.obj (DerivedCategory.Q.obj R.resolution))),
        o ≫ D.r ≫ D.i = P.r ≫ P.i ≫ o ∧
        (∀ (δ : H.obj (V₀.pullback⟦(1 : ℤ)⟧) ⟶ (H.obj N)⟦(1 : ℤ)⟧), Triangle.mk o b δ ∈ distTriang (DerivedCategory (DifferentialStackModules U.X)) →
          D.r ≫ D.i ≫ b = b → δ ≫ (P.r ≫ P.i)⟦(1 : ℤ)⟧' = δ) ∧
        ∀ J' : RelativeDmCotangentPresentation (X := U.X) (S := C.X) g.left,
          H.map R.morphism ≫ (RelativeDmCotangentDescent hZ hU.1 hC.1 hC.1 u g.left τ (𝟙 _) c₀ R.presentation J').val =
            D.r ≫ W.map G.morphism ≫
              (RelativeDmCotangentDescent hQ.1 hU.1 hC.1 hC.1 q.left g.left w.left (𝟙 _) a G.presentation J').val),
      goal) → goal

/-- **The binary class from the input of the case of no arm.** If a class on a stack has
the input of the case of no arm, then its restriction to the open part is the flat pullback
of the virtual class of the theory over the point. -/
theorem bigJFixed_nocut_input
    {X U : StackOver S₀}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (j : StackOver.Hom U X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left)
    {κ : ℤ} (A : rationalChowGroup X.X κ)
    (hB : SmoothAlgebraicStackOfDimension pt 0) {r₁ r₀ : ℕ}
    {Y : StackOver S₀} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y pt) (l : StackOver.Hom U Y)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (F : RelativePerfectObstructionTheory (X := Y.X) (Y := schemeStack S₀) z.left hY.1 hB.1)
    (HG : BehrendFantechiConeWitness hY hB z F r₁ r₀)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0)
    (input : BigJFixedNocutInput hX hU j hj A hB hY z l I v hv hs rep split F HG flat pure) :
        ∃ hd : κ = 0 + (r₀ : ℤ) - r₁,
          rationalChowReindex (X := U.X) hd (openChowRestriction hU hX j hj κ A) =
            rationalChowReindex (X := U.X) (Int.add_zero (0 + (r₀ : ℤ) - r₁))
              (rationalChowFlatPullback hU hY l flat 0 pure _ (behrendFantechiVirtualClass hY hB z F HG)) := by
  refine input.elim _ ?_
  intro M Q C c s₁ s₀ hM hQ e f ee ef hp hf hC q G J hk model x p e₀ Z hZ u p₀ hu R J₀ V₀ A₀ hj₀ N
    hm e₁ r hr τ compat
  exact bigJFixed_nocut_central hX hM hQ hU e f ee ef hp hf j hj A hC q G J hk model x hB p hY z l
    I v hv hs rep split e₀ F HG flat pure hZ u p₀ hu R J₀ V₀ A₀ hj₀ hm e₁ r hr τ compat

end HodgeAtoms.Stack
