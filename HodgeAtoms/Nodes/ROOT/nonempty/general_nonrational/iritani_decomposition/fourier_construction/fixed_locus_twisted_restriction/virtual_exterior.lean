module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_virtual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_pure

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- The virtual class on a product with a product presentation of the
marked cone is the exterior product of the factor virtual classes. -/
theorem bigJFixed_virtual_exterior {K : Type} [Field K]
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
      (_em : (q.left ≫ p.left : U.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ m.left)
      (_hn : 0 ≤ l + (r₀ : ℤ))
      (_mem : ∀ T z, (J.presentation.cone.subcone.inverseImage J.presentation.quotient.left).objects.prop T z ↔
        (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left).objects.prop T
          ((v'.left.app T).toFunctor.obj z) ∧
        (I.presentation.cone.subcone.inverseImage I.presentation.quotient.left).objects.prop T
          ((w.left.app T).toFunctor.obj z)),
      rationalChowReindex degree
        ((bigJFixed_chow_product hX hY hP x y xy a b).exists.choose
          (behrendFantechiVirtualClass hX hA i E H) (behrendFantechiVirtualClass hY hB j F I)) =
        behrendFantechiVirtualClass hP hD k G J := by
  intro a b c V W U f g m degree Q hQ v z v' w vz vw p q cp cq ez ev em hn mem
  apply (bigJFixed_product_virtual hX hY hP x y xy hA hB hD i j k E F G H I J
    degree hQ v z v' w vz vw p q cp cq ez ev em).mpr
  let C := H.presentation.cone.subcone.inverseImage H.presentation.quotient.left
  let L := I.presentation.cone.subcone.inverseImage I.presentation.quotient.left
  let N := J.presentation.cone.subcone.inverseImage J.presentation.quotient.left
  have hC := isSeparatedDMFiniteType_closedSubstack V H.presentation.bundleDM C
  have hd := bigJFixed_cone_pure (C.toStackOver V) hC (l + (r₀ : ℤ)).toNat (by
    rw [Int.toNat_of_nonneg hn]
    exact H.coneDimension)
  have product := bigJFixed_closed_product H.presentation.bundleDM I.presentation.bundleDM
    J.presentation.bundleDM v' w vw C L N mem (a+r) (b+s) _ (by omega) hd
  have shift {l n : ℤ} (e : l = n) :
      rationalChowReindex e (closedSubstackFundamentalChowClass U J.presentation.bundleDM N l) =
        closedSubstackFundamentalChowClass U J.presentation.bundleDM N n := by
    subst n
    rfl
  have index : (a+r)+(b+s) = c+((r+s : ℕ) : ℤ) := by omega
  exact (congrArg (rationalChowReindex index) product).trans (shift index)

end HodgeAtoms
