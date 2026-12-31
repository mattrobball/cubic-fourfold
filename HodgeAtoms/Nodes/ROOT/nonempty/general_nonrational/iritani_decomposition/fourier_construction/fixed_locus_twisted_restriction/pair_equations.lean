module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_blocks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_solutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame.api
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- Choose dual presentations so that each pair of affine conormal frames admits a product frame whose point equations split. -/
theorem bigJFixed_pair_equations {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n t : ℤ} {r s r₀ s₀ t₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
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
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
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
    ∀ (a : BigJFixedFrame H) (b : BigJFixedFrame I), ∃ c : BigJFixedFrame J,
      ∀ z : P.X.toSchPseudofunctor.CoGrothendieck,
        (Nonempty ((Pseudofunctor.CoGrothendieck.map x.left).obj z ⟶ a.c.point) →
          Nonempty ((Pseudofunctor.CoGrothendieck.map y.left).obj z ⟶ b.c.point) →
          Nonempty (z ⟶ c.c.point)) ∧
        ∀ m : (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op z),
          c.Solves z m ↔
            a.Solves ((Pseudofunctor.CoGrothendieck.map x.left).obj z)
              ((stackFiniteLocallyFree_biprod_fst M' N').val.app (op z) m) ∧
            b.Solves ((Pseudofunctor.CoGrothendieck.map y.left).obj z)
              ((stackFiniteLocallyFree_biprod_snd M' N').val.app (op z) m) := by
  intro α β U V L R l' ι ψ res morph left right
  obtain ⟨M, N, H, I, J, diff, frames⟩ :=
    bigJFixed_frame_blocks hX hY hP x y hA hB hD i j k E F G hE hF hG u v e f
      L R l' ι ψ res morph left right
  refine ⟨M, N, H, I, J, ?_⟩
  intro M' N' a b
  obtain ⟨W, p, q, c, d, hw, hc, hd, hs, ht⟩ :=
    bigJFixed_frame_chart x y xy i j k u v uv e f a.c b.c a.affine b.affine
  have lift := bigJFixed_frame_lift x y xy i j k u v e f a.c b.c W p q c d hc hd hs
  obtain ⟨s', good, projs⟩ := frames a b W p q
  refine ⟨⟨W, hw, a.n + b.n, Fin.append (fun t => p.conormalSection (a.w t))
    (fun t => q.conormalSection (b.w t)), s', good⟩, ?_⟩
  intro z
  refine ⟨?_, fun m => (BigJFixedFrame.Solves_iff _ z m).trans (bigJFixed_pair_solutions hX hY hP x y hA hB hD i j k E F G u v e f
    M N H I J a b W p q c d hw hs ht lift diff s' projs z m)⟩
  rintro ⟨σ⟩ ⟨τ⟩
  obtain ⟨θ, -⟩ := lift z σ τ
  exact ⟨θ⟩

end HodgeAtoms
