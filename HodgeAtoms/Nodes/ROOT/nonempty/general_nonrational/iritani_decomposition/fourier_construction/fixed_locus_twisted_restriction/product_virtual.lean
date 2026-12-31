module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_flat_both
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_cycle
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- On product presentations the virtual product identity is equivalent
to the fundamental cycle identity of the marked cones in the bundles. -/
theorem bigJFixed_product_virtual {K : Type} [Field K]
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
    (H : BehrendFantechiConeWitness hX hA i E r r₀)
    (I : BehrendFantechiConeWitness hY hB j F s s₀)
    (J : BehrendFantechiConeWitness hP hD k G (r+s) t₀) :
    let a := l + (r₀ : ℤ) - r
    let b := n + (s₀ : ℤ) - s
    let c := t + (t₀ : ℤ) - ((r+s : ℕ) : ℤ)
    let V := H.presentation.bundle
    let W := I.presentation.bundle
    let U := J.presentation.bundle
    let f := H.presentation.projection
    let g := I.presentation.projection
    let m := J.presentation.projection
    ∀ (degree : a+b = c) {Q : StackOver (Spec (CommRingCat.of K))}
      (_hQ : IsSeparatedDMFiniteType Q) (v : StackOver.Hom Q V) (z : StackOver.Hom Q Y)
      (v' : StackOver.Hom U V) (w : StackOver.Hom U W)
      (_vz : IsTwoCartesian v.left z.left V.toBase Y.toBase)
      (vw : IsTwoCartesian v'.left w.left V.toBase W.toBase)
      (p : StackOver.Hom Q P) (q : StackOver.Hom U Q)
      (_cp : IsTwoCartesian v.left p.left f.left x.left)
      (_cq : IsTwoCartesian w.left q.left g.left z.left)
      (_ez : (p.left ≫ y.left : Q.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ z.left)
      (_ev : (q.left ≫ v.left : U.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor) ≅ v'.left)
      (_em : (q.left ≫ p.left : U.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ m.left),
      rationalChowReindex degree
        ((bigJFixed_chow_product hX hY hP x y xy a b).exists.choose
          (behrendFantechiVirtualClass hX hA i E H) (behrendFantechiVirtualClass hY hB j F I)) =
        behrendFantechiVirtualClass hP hD k G J ↔
      rationalChowReindex (show (a+r)+(b+s) = c+((r+s : ℕ) : ℤ) by omega)
        ((bigJFixed_chow_product H.presentation.bundleDM I.presentation.bundleDM
          J.presentation.bundleDM v' w vw (a+r) (b+s)).exists.choose
          (closedSubstackFundamentalChowClass V H.presentation.bundleDM
            (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left) (a+r))
          (closedSubstackFundamentalChowClass W I.presentation.bundleDM
            (I.presentation.cone.subcone.inverseImage I.presentation.quotient.left) (b+s))) =
        closedSubstackFundamentalChowClass U J.presentation.bundleDM
          (J.presentation.cone.subcone.inverseImage J.presentation.quotient.left) (c+((r+s : ℕ) : ℤ)) := by
  intro a b c V W U f g m degree Q hQ v z v' w vz vw p q cp cq ez ev em
  have hx := (bigJFixed_bundle_cycle hX hA i E H _).mp rfl
  have hy := (bigJFixed_bundle_cycle hY hB j F I _).mp rfl
  have pull := bigJFixed_product_flat_both hX hY H.presentation.bundleDM I.presentation.bundleDM
    hP hQ J.presentation.bundleDM x y v z v' w xy vz vw f g p q m cp cq ez ev em r s
    H.presentation.projectionFlat H.presentation.projectionDim
    I.presentation.projectionFlat I.presentation.projectionDim
    J.presentation.projectionFlat J.presentation.projectionDim a b
    (behrendFantechiVirtualClass hX hA i E H) (behrendFantechiVirtualClass hY hB j F I)
  rw [hx, hy] at pull
  rw [bigJFixed_bundle_cycle hP hD k G J, rationalChowFlatPullback_reindex,
    ← pull, rationalChowReindex_trans_apply]

end HodgeAtoms
