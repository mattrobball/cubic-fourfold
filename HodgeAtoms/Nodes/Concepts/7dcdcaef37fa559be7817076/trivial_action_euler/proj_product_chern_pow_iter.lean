module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The iterated product `P^{n_r} × ... × P^{n_1} × X` attached to a list of
projective-space dimensions, built recursively on the left. -/
def projProductIter (K : Type u) [CommRing K] :
    List ℕ → StackOver (Spec (CommRingCat.of K)) → StackOver (Spec (CommRingCat.of K))
  | [], X => X
  | n :: ns, X =>
      StackOver.twoFibreProduct (toBaseHomL (projStack K n))
        (toBaseHomL (projProductIter K ns X))

/-- The iterated product of projective spaces over a separated finite-type
Deligne–Mumford stack is again separated Deligne–Mumford of finite type. -/
theorem projProductIter_dm (K : Type u) [Field K] :
    ∀ (ns : List ℕ) (X : StackOver (Spec (CommRingCat.of K))),
      IsSeparatedDMFiniteType X →
        IsSeparatedDMFiniteType (projProductIter K ns X)
  | [], _, hX => hX
  | n :: ns, X, hX =>
      twoFibreProduct_dmFiniteType (projProductIter_dm K ns X hX)
        (baseStackL_dm K) (projStack_dm K n)
        (toBaseHomL (projProductIter K ns X)) (toBaseHomL (projStack K n))

/-- Pull back a bundle recursively along the projections of the iterated product
`P^{n_r} × ... × P^{n_1} × X`. -/
def pullbackIter (K : Type u) [CommRing K]
    {X : StackOver (Spec (CommRingCat.of K))} :
    (ns : List ℕ) → StackFiniteLocallyFreeModule X.X →
      StackFiniteLocallyFreeModule (projProductIter K ns X).X
  | [], B => B
  | n :: ns, B =>
      stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
          (toBaseHomL (projProductIter K ns X))).left
        (pullbackIter K ns B)

/-- The pullback of a constant-rank bundle along the iterated product projection
has the same rank. -/
theorem pullbackIter_rank (K : Type u) [CommRing K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (B : StackFiniteLocallyFreeModule X.X) (d : ℕ)
    (hB : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = d) :
    ∀ (ns : List ℕ)
      (x : (projProductIter K ns X).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((pullbackIter K ns B).pullback x).rank t = d
  | [], x, t => hB x t
  | n :: ns, x, t =>
      stackFiniteLocallyFree_pullback_rank
        (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
          (toBaseHomL (projProductIter K ns X))).left
        (pullbackIter K ns B) d (pullbackIter_rank K B d hB ns) x t

/-- If the `k`-th power of the total `j`-th Chern operation of a constant-rank bundle
`B` vanishes on `X`, then the same power vanishes on every iterated product
`P^{n_r}_K × ... × P^{n_1}_K × X`, assuming the hyperplane-complement flat pullback
surjectivity for every separated finite-type base over `K`. -/
theorem projProductIter_chernOperationTotal_pow_eq_zero
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (B : StackFiniteLocallyFreeModule X.X) (d : ℕ)
    (hB : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = d)
    (j k : ℕ)
    (hXnil : chernOperationTotal X hX B d hB j ^ k = 0)
    (hsurj : ∀ (Y : StackOver (Spec (CommRingCat.of K)))
      (hY : IsSeparatedDMFiniteType Y), ∀ n : ℕ,
      projProductHyperplanePullbackSurj K Y hY n) :
    ∀ ns : List ℕ,
      chernOperationTotal (projProductIter K ns X) (projProductIter_dm K ns X hX)
        (pullbackIter K ns B) d (pullbackIter_rank K B d hB ns) j ^ k = 0 := by
  intro ns
  induction ns with
  | nil => exact hXnil
  | cons n ns ih =>
      let Y := projProductIter K ns X
      let hY : IsSeparatedDMFiniteType Y := projProductIter_dm K ns X hX
      let BY := pullbackIter K ns B
      let hBY : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (BY.pullback x).rank t = d := pullbackIter_rank K B d hB ns
      exact projProduct_chernOperationTotal_pow_eq_zero
        Y hY BY d hBY j k ih (hsurj Y hY) n

end HodgeAtoms.Stack
