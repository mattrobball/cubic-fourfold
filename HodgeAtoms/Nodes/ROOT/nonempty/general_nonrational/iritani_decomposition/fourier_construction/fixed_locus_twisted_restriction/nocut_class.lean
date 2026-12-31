module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matched_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_open
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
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

/-- For the zero-arm tower, only the source triangle on the two pulled-back
resolutions is required. The two local theories and their virtual classes
are constructed by open and split étale restriction, respectively. -/
theorem bigJFixed_nocut_class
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
    : ∃ w : StackOver.Hom U Q,
      Nonempty ((w.left ≫ f.left : U.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅
        j.left ≫ e.left) ∧
      representableOpenImmersion Q.X.toSchPseudofunctor U.X.toSchPseudofunctor w.left ∧
      ∀ (g : StackOver.Hom U C)
        (a : (w.left ≫ q.left : U.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
          g.left ≫ 𝟙 C.X.toSchPseudofunctor)
        (hf : p.left = g.left.vcomp C.toBase)
        (P : RelativeDmCotangentPresentation (X := U.X) (S := C.X) g.left)
        (K : RelativeDmCotangentPresentation (X := U.X) (S := schemeStack S₀) p.left)
        (T : StackCotangentTransitivityForComposite (X := U.X) (B := C.X) (S := schemeStack S₀)
          g.left C.toBase hU.1 hC.1 hB.1 P (hf ▸ K)),
      let W := dmStackDerivedPullback (X := Q.X) (X' := U.X) w.left hQ.1 hU.1
      let L := dmStackDerivedPullback (X := Y.X) (X' := U.X) l.left hY.1 hU.1
      let ψ := W.map G.morphism ≫
        (RelativeDmCotangentDescent hQ.1 hU.1 hC.1 hC.1 q.left g.left w.left (𝟙 _) a G.presentation P).val
      ∀ (i : L.obj (DerivedCategory.Q.obj F.resolution) ⟶ W.obj (DerivedCategory.Q.obj G.resolution))
        (δ : T.pullback⟦(1 : ℤ)⟧ ⟶ (L.obj (DerivedCategory.Q.obj F.resolution))⟦(1 : ℤ)⟧),
        Triangle.mk i (ψ ≫ T.transitivity) δ ∈ distTriang (DerivedCategory (DifferentialStackModules U.X)) →
        ∃ hd : κ = 0 + (r₀ : ℤ) - r₁,
          rationalChowReindex (X := U.X) hd (openChowRestriction hU hX j hj κ A) =
            rationalChowReindex (X := U.X) (Int.add_zero (0 + (r₀ : ℤ) - r₁))
              (rationalChowFlatPullback hU hY l flat 0 pure _ (behrendFantechiVirtualClass hY hB z F HG)) := by
  obtain ⟨w,cell,hw,res⟩ := bigJFixed_central_open hX hM hQ hU e f ee ef hp hf j hj A hC q G J hk model
  refine ⟨w,cell,hw,?_⟩
  intro g a hpg P K T W L ψ i δ tri
  obtain ⟨R,H,rfl,⟨β,hβ⟩,restr⟩ := res g a P
  obtain ⟨E,rfl,hc,_,⟨HE⟩⟩ := bigJFixed_ordered_theory z p l I v hv hs rep split e₀ hY hU hB F HG K
  obtain ⟨α,hα⟩ := hc
  have hm : R.morphism = β.inv ≫ ψ := by
    rw [← β.inv_hom_id_assoc R.morphism, hβ]
    rfl
  have ht : Triangle.mk (α.inv ≫ i) (ψ ≫ T.transitivity) (δ ≫ α.hom⟦(1 : ℤ)⟧') ∈ distTriang (DerivedCategory (DifferentialStackModules U.X)) := by
    refine isomorphic_distinguished _ tri _ (Triangle.isoMk _ _ α.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    all_goals simp
    exact Category.comp_id δ
  obtain ⟨hd,he⟩ := bigJFixed_matched_class hU x hB hC p g hpg E HE R.presentation T ψ ht
    R H β.symm rfl (heq_of_eq hm) hY z l I v hv hs rep split e₀ F HG ⟨α,hα⟩ flat pure
  refine ⟨hk.trans hd,?_⟩
  rw [← rationalChowReindex_trans_apply hk hd, restr, he]

end HodgeAtoms.Stack
