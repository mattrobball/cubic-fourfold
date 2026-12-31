module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matched_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_open
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_ambient
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

/-- In the zero-arm case compare the central model and the fixed theory
on the actual open ordering chart. Only the compatibility equations on
the pulled ambient theory are required, before projection to fixed terms. -/
theorem bigJFixed_nocut_central
    {X M Q U C : StackOver S₀} {c κ : ℤ} {s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hM : IsSeparatedDMFiniteType M)
    (hQ : IsSeparatedDMFiniteType Q) (hU : IsSeparatedDMFiniteType U)
    (e : StackOver.Hom X M) (f : StackOver.Hom Q M)
    (ee : e.left.IsFiberwiseEquiv) (ef : f.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hM e) (hf : IsProperMorphismDMStacks hQ hM f)
    (j : StackOver.Hom U X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left)
    (A : rationalChowGroup X.X κ)
    (hC : SmoothAlgebraicStackOfDimension C c) (q : StackOver.Hom Q C)
    (G : RelativePerfectObstructionTheory (X := Q.X) (Y := C.X) q.left hQ.1 hC.1)
    (J : BehrendFantechiConeWitness hQ hC q G s₁ s₀)
    (hk : κ = c + (s₀ : ℤ) - s₁)
    (model : chowProperPushforward ℂ _ hX hM e hp (rationalChowReindex hk A) =
      chowProperPushforward ℂ _ hQ hM f hf (behrendFantechiVirtualClass hQ hC q G J))
    (x : GeometricPoint U.X)
    (hB : SmoothAlgebraicStackOfDimension pt 0)
    (p : StackOver.Hom U pt) {r₁ r₀ : ℕ}
    {Y : StackOver S₀} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y pt) (l : StackOver.Hom U Y)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (e₀ : (l.left ≫ z.left : U.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
    (F : RelativePerfectObstructionTheory (X := Y.X) (Y := schemeStack S₀) z.left hY.1 hB.1)
    (HG : BehrendFantechiConeWitness hY hB z F r₁ r₀)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0)

    {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (u : StackInGroupoids.Hom Z C.X) (p₀ : StackInGroupoids.Hom Z (schemeStack S₀))
    (hu : p₀ = u.vcomp C.toBase)
    (R : RelativePerfectObstructionTheory (X := Z) (Y := C.X) u hZ hC.1)
    (J₀ : RelativeDmCotangentPresentation p₀)
    (V₀ : StackCotangentTransitivityForComposite (X := Z) (B := C.X) (S := schemeStack S₀)
      u C.toBase hZ hC.1 hB.1 R.presentation (hu ▸ J₀))
    (A₀ : StableMapAbsoluteObstructionTheory (X := Z) (B := C.X) (S := schemeStack S₀)
      u C.toBase p₀ hu hZ hC.1 hB.1 R J₀ V₀)
    (hj₀ : J₀.base = schemeStackSmoothAtlas S₀)
    {N : DerivedCategory (DifferentialStackModules Z)}
    (hm : PerfectAmplitudeComplex Z hZ N)
    (e₁ : N ≅ A₀.homotopyFiber.fiber)
    (r : N ⟶ J₀.cotangentObject hZ hB.1)
    (hr : HEq r (e₁.hom ≫ A₀.morphism))
    (τ : StackInGroupoids.Hom U.X Z)
    (compat : ∀ w : StackOver.Hom U Q,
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
              (RelativeDmCotangentDescent hQ.1 hU.1 hC.1 hC.1 q.left g.left w.left (𝟙 _) a G.presentation J').val) :
        ∃ hd : κ = 0 + (r₀ : ℤ) - r₁,
          rationalChowReindex (X := U.X) hd (openChowRestriction hU hX j hj κ A) =
            rationalChowReindex (X := U.X) (Int.add_zero (0 + (r₀ : ℤ) - r₁))
              (rationalChowFlatPullback hU hY l flat 0 pure _ (behrendFantechiVirtualClass hY hB z F HG)) := by
  obtain ⟨w,cell,hw,res⟩ := bigJFixed_nocut_class hX hM hQ hU e f ee ef hp hf j hj A hC q G J hk
    model x hB p hY z l I v hv hs rep split e₀ F HG flat pure
  obtain ⟨g,a,hg,c₀,w₀,P,D,ha,hc,hψ⟩ := compat w cell hw
  obtain ⟨J',K,T,_,src⟩ := bigJFixed_nocut_ambient C.toBase hZ hU.1 hC.1 hB.1 hC.2.1 τ hu R J₀ V₀ A₀
    hj₀ hm e₁ r hr c₀ w₀ P D ha (fun δ _ tri _ => hc δ tri)
  obtain ⟨δ,tri⟩ := src _ (hψ J')
  have lift {p₁ p₂ : StackInGroupoids.Hom U.X (schemeStack S₀)} (h : p₁ = p₂)
      (K₂ : RelativeDmCotangentPresentation (X := U.X) (S := schemeStack S₀) p₂) :
      ∃ K₁ : RelativeDmCotangentPresentation (X := U.X) (S := schemeStack S₀) p₁, (h ▸ K₁) = K₂ := by
    subst p₁
    exact ⟨K₂,rfl⟩
  obtain ⟨K₀,rfl⟩ := lift hg K
  exact res g a hg J' K₀ T _ δ tri

end HodgeAtoms.Stack
