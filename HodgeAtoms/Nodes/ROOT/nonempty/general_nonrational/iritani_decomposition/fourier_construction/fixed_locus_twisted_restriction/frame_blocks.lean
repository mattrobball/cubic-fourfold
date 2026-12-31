module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_frame_square
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- Dual presentations for a termwise sum can be chosen with split differential image and concatenated conormal frames along commuting chart morphisms. -/
theorem bigJFixed_frame_blocks {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n t : ℤ} {r s r₀ s₀ t₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D t)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (hE : E.ConeHypotheses hX hA i r r₀)
    (hF : F.ConeHypotheses hY hB j s s₀)
    (hG : G.ConeHypotheses hP hD k (r+s) t₀)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left) :
    let α := (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e E.presentation G.presentation).val
    let β := (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f F.presentation G.presentation).val
    let U := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)
    let V := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)
    letI : U.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)).choose
    letI : V.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)).choose
    ∀ (L R : CochainComplex (DifferentialStackModules P.X) ℤ)
      (ι₁ : (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ L)
      (ι : (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj F.resolution ≅ R)
      (ψ : Q.obj (L ⊞ R) ⟶ G.presentation.cotangentObject hP.1 hD.1),
      G.resolution = (L ⊞ R) → HEq G.morphism ψ →
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism x.left hX.1 hP.1)).app E.resolution ≫
        Q.map ι₁.hom ≫ Q.map (biprod.inl : L ⟶ (L ⊞ R)) ≫ ψ = (dmStackDerivedPullback x.left hX.1 hP.1).map E.morphism ≫ α →
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing P.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism y.left hY.1 hP.1)).app F.resolution ≫
        Q.map ι.hom ≫ Q.map (biprod.inr : R ⟶ (L ⊞ R)) ≫ ψ = (dmStackDerivedPullback y.left hY.1 hP.1).map F.morphism ≫ β →
    ∃ (M : StackFiniteLocallyFreeModule X.X) (N : StackFiniteLocallyFreeModule Y.X)
      (H : BigJFixedConeTest hX hA i E r r₀ M) (I : BigJFixedConeTest hY hB j F s s₀ N)
      (J : BigJFixedConeTest hP hD k G (r+s) t₀ (stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_pullback x.left M) (stackFiniteLocallyFree_pullback y.left N))),
    let M' := stackFiniteLocallyFree_pullback x.left M
    let N' := stackFiniteLocallyFree_pullback y.left N
    (∀ (z : P.X.toSchPseudofunctor.CoGrothendieck)
        (m : (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op z)),
      (∃ d, J.δ.val.app (op z) d = m) ↔
        (∃ d, H.δ.val.app (op ((Pseudofunctor.CoGrothendieck.map x.left).obj z)) d =
          (stackFiniteLocallyFree_biprod_fst M' N').val.app (op z) m) ∧
        (∃ d, I.δ.val.app (op ((Pseudofunctor.CoGrothendieck.map y.left).obj z)) d =
          (stackFiniteLocallyFree_biprod_snd M' N').val.app (op z) m)) ∧
    ∀ (a : BigJFixedFrame H) (b : BigJFixedFrame I) (W : RelativeConeEmbeddingChart k.left)
      (L' : EmbeddingChartMorphism (g := x.left) (i := u.left) e a.c W)
      (R' : EmbeddingChartMorphism (g := y.left) (i := v.left) f b.c W),
      ∃ (s' : Fin (a.n + b.n) →
        (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op W.point)),
        IsConormalFrame hP.1 hD.1 G.presentation J.P.differential (J.P.iso.hom ≫ G.morphism)
          _ J.frameIso₁ W (Fin.append (fun t => L'.conormalSection (a.w t)) (fun t => R'.conormalSection (b.w t))) s' ∧
        (∀ t, (stackFiniteLocallyFree_biprod_fst M' N').val.app (op W.point) (s' t) =
          Fin.append (fun i => M.carrier.val.map L'.pointMap.op (a.s i)) (fun _ : Fin b.n => 0) t) ∧
        (∀ t, (stackFiniteLocallyFree_biprod_snd M' N').val.app (op W.point) (s' t) =
          Fin.append (fun _ : Fin a.n => 0) (fun i => N.carrier.val.map R'.pointMap.op (b.s i)) t) := by
  intro α β U V L R l' ι ψ res morph left right
  obtain ⟨M, N, H, I, J, diff, p, q, hn, hz⟩ :=
    bigJFixed_test_sum hX hY hP x y hA hB hD i j k E F G hE hF hG u v e f
      L R l' ι ψ res morph left right
  refine ⟨M, N, H, I, J, diff, ?_⟩
  intro a b W L' R'
  exact bigJFixed_frame_sum p q hn hz W
    (IsConormalFrame.map_morphism hX.1 hP.1 hA.1 hD.1 E.presentation G.presentation
      H.P E.morphism M H.frameIso₁ L' a.w a.s a.good)
    (IsConormalFrame.map_morphism hY.1 hP.1 hB.1 hD.1 F.presentation G.presentation
      I.P F.morphism N I.frameIso₁ R' b.w b.s b.good)

end HodgeAtoms
