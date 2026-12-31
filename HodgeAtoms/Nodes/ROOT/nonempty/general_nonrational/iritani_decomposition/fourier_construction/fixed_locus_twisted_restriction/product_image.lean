module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bilinear
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Exterior multiplication by a proper image of a fundamental class
can be computed on the product with the source of the proper map. -/
theorem bigJFixed_product_image {K : Type} [Field K]
    {X Y P I R : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (hI : IsSeparatedDMFiniteType I)
    (i : StackOver.Hom I X) (hi : IsProperMorphismDMStacks hI hX i)
    (hR : IsSeparatedDMFiniteType R)
    (r : StackOver.Hom R P) (hr : IsProperMorphismDMStacks hR hP r)
    (m : StackOver.Hom R I) (sq : IsTwoCartesian m.left r.left i.left x.left)
    (a b : ℤ) (d : ℕ) (ha : b + d = a + b) :
    let f : StackOver.Hom R Y := show R.toOver ⟶ Y.toOver from r ≫ y
    ∀ (hf : IsFlatMorphismDMStacks f.left) (hd : IsPureRelativeDimensionDMStacks f.left d),
      (bigJFixed_chow_product hX hY hP x y prod a b).exists.choose
        (chowProperPushforward K a hI hX i hi
          (closedSubstackFundamentalChowClass I hI (ClosedSubstack.top _) a)) =
      (chowProperPushforward K (a+b) hR hP r hr).comp
        ((rationalChowReindex ha).comp (rationalChowFlatPullback hR hY f hf d hd b)) := by
  intro f hf hd
  apply rationalChowGroup_linearMap_ext hY b
  intro J
  rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY J.1 b J.2]
  let j := J.1.W.inclusionOver Y
  let s := StackOver.twoFibreProductFst y j
  obtain ⟨hJ, hj, hS, hs, hg, he, eq⟩ :=
    bigJFixed_product_generator hY hP y x (isTwoCartesian_swap prod) J.1 b J.2
  have hb : a + (b.toNat : ℤ) = a+b := by have := J.2.2; omega
  refine (LinearMap.congr_fun ((bigJFixed_chow_product hX hY hP x y prod a b).exists.choose_spec.2
    J.1 J.2 hS hs hg he) _).trans ?_
  rw [← eq]
  exact (bigJFixed_product_pair hX hY hP x y hI hJ i hi j hj hR hS r hr s hs m
    (StackOver.twoFibreProductSnd y j) sq (isTwoCartesian_snd_fst y.left j.left)
    ha hb hf hd hg he).symm

end HodgeAtoms
