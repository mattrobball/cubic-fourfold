module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The hyperplane closed substack is the inverse image of the scheme hyperplane. -/
theorem projProductHyperplane_def (K : Type u) [CommRing K] (n : ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) :
    projProductHyperplane K n X =
      (Classical.choose (closedSubstack_of_isClosedImmersion
        (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))).inverseImage
          (StackOver.twoFibreProductFst
            (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)).left := by
  rfl

/-- The unfolding equation of the hyperplane-complement pullback surjectivity predicate. -/
theorem projProductHyperplanePullbackSurj_def (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X) (n : ℕ) :
    projProductHyperplanePullbackSurj K X hX n =
      let P := StackOver.twoFibreProduct (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
      let q := StackOver.twoFibreProductSnd
        (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
      let H := projProductHyperplane K n X
      let hP : IsSeparatedDMFiniteType P :=
        twoFibreProduct_dmFiniteType hX (baseStackL_dm K) (projStack_dm K (n + 1))
          (toBaseHomL X) (toBaseHomL (projStack K (n + 1)))
      let hH : IsSeparatedDMFiniteType (H.toStackOver P) :=
        isSeparatedDMFiniteType_closedSubstack P hP H
      let hU : IsSeparatedDMFiniteType (H.openComplement P).1 :=
        chowLocalizationOpenGood P H hP
      let uX : StackOver.Hom (H.openComplement P).1 X :=
        Over.homMk ((H.openComplement P).2.left ≫ q.left)
          (by rw [Category.assoc, Over.w q, Over.w (H.openComplement P).2])
      let hj := representableOpenImmersion_flat_pure_zero
        (H.openComplement P).2.left (chowLocalizationOpenComplementRepresentable P H)
      let qfp := projProductPr_flat_pureL K (n + 1) X hX
      let hu := flat_and_pure_rel_dim_comp hU hP hX (H.openComplement P).2 q
        hj.1 qfp.1 0 (n + 1) hj.2 qfp.2
      let huFlat : IsFlatMorphismDMStacks uX.left := hu.1
      let huDim : IsPureRelativeDimensionDMStacks uX.left (n + 1) := hu.2
      ∀ (k' : ℤ)
        (y : rationalChowGroup (H.openComplement P).1.X (k' + ((n + 1 : ℕ) : ℤ))),
        ∃ a : rationalChowGroup X.X k',
          rationalChowFlatPullback hU hX uX huFlat (n + 1) huDim k' a = y := by
  rfl

end HodgeAtoms.Stack
