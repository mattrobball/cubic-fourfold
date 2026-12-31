module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.native_cone_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_assemble
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- The pulled comparison for a factor has a presentation by the pulled double complex. -/
theorem bigJFixed_test_on_factor {K : Type} [Field K] {X A : StackOver (Spec (CommRingCat.of K))}
    {l : ℤ} {r r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hA : SmoothAlgebraicStackOfDimension A l)
    (i : StackOver.Hom X A) (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (hE : E.ConeHypotheses hX hA i r r₀)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (x : StackInGroupoids.Hom P X.X)
    {Z : DerivedCategory (DifferentialStackModules P)}
    (α : (dmStackDerivedPullback x hX.1 hP).obj (E.presentation.cotangentObject hX.1 hA.1) ⟶ Z) :
    let η := inducedEtaleRingedToposMorphism x hX.1 hP
    let U := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing P.toSchPseudofunctor) η
    letI : U.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing P.toSchPseudofunctor) η).choose
    ∀ {L : CochainComplex (DifferentialStackModules P) ℤ}
      (ι : (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ L)
      (ψ : Q.obj L ⟶ Z),
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing P.toSchPseudofunctor) η).app E.resolution ≫
        Q.map ι.hom ≫ ψ = (dmStackDerivedPullback x hX.1 hP).map E.morphism ≫ α →
    ∃ (M : StackFiniteLocallyFreeModule X.X) (H : BigJFixedConeTest hX hA i E r r₀ M)
      (p : (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (U.map H.P.differential) (by decide)) ≅ L),
      (DerivedCategory.Q (C := DifferentialStackModules P)).map p.hom ≫ ψ = (pullbackPresentationIso x hX.1 hP H.P).hom ≫
        (dmStackDerivedPullback x hX.1 hP).map E.morphism ≫ α := by
  intro η U L ι ψ h
  refine (bigJFixed_native_cone_test hX hA i E hE).elim fun M hM => hM.elim fun H hH =>
    hH.elim fun a ha => ⟨M, H, bigJFixed_test_pull hX hA i E H a ha hP x α ι ψ h⟩

/-- Choose dual presentations for a termwise sum with split image of the dual differential and compatible inclusions of both pulled back presentations. -/
theorem bigJFixed_test_sum {K : Type} [Field K]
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
    ∃ (p : BigJFixedTermInclusion (U.map H.P.differential) J.P.differential
          ((pullbackPresentationIso x.left hX.1 hP.1 H.P).hom ≫
            (dmStackDerivedPullback x.left hX.1 hP.1).map E.morphism ≫ α)
          (J.P.iso.hom ≫ G.morphism) (stackFiniteLocallyFree_biprod_fst M' N')
          (dualTermIso hX.1 hP.1 x.left M H.P.neg H.P.neg_locallyFree H.frameIso₁) J.frameIso₁)
      (q : BigJFixedTermInclusion (V.map I.P.differential) J.P.differential
          ((pullbackPresentationIso y.left hY.1 hP.1 I.P).hom ≫
            (dmStackDerivedPullback y.left hY.1 hP.1).map F.morphism ≫ β)
          (J.P.iso.hom ≫ G.morphism) (stackFiniteLocallyFree_biprod_snd M' N')
          (dualTermIso hY.1 hP.1 y.left N I.P.neg I.P.neg_locallyFree I.frameIso₁) J.frameIso₁),
      IsIso (biprod.desc p.neg q.neg) ∧ IsIso (biprod.desc p.zero q.zero) := by
  refine fun L R l' ι ψ res morph left right => ?_
  refine (bigJFixed_test_on_factor hX hA i E hE hP.1 x.left
    (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e E.presentation G.presentation).val l'
    (Q.map (biprod.inl : L ⟶ (L ⊞ R)) ≫ ψ) left).elim fun M h => h.elim fun H h => h.elim fun p hp => ?_
  refine (bigJFixed_test_on_factor hY hB j F hF hP.1 y.left
    (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f F.presentation G.presentation).val ι
    (Q.map (biprod.inr : R ⟶ (L ⊞ R)) ≫ ψ) right).elim fun N h => h.elim fun I h => h.elim fun q hq => ?_
  exact ⟨M, N, H, I, bigJFixed_test_assemble hX hY hP x y hA hB hD i j k E F G hG M N H I
    ψ res morph p q _ _ hp hq⟩

end HodgeAtoms
