module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern

public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack

namespace HodgeAtoms

/-- Exchanging the projections exchanges the two factors of the exterior product. -/
theorem bigJFixed_product_swap {K : Type} [Field K]
    {X Y P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (a b : ℤ) (α : rationalChowGroup X.X a) (β : rationalChowGroup Y.X b) :
    rationalChowReindex (add_comm a b)
      ((bigJFixed_chow_product hX hY hP x y prod a b).exists.choose α β) =
    (bigJFixed_chow_product hY hX hP y x (isTwoCartesian_swap prod) b a).exists.choose β α := by
  let F := (bigJFixed_chow_product hX hY hP x y prod a b).exists
  let G := (bigJFixed_chow_product hY hX hP y x (isTwoCartesian_swap prod) b a).exists
  suffices h : (rationalChowReindex (add_comm a b)).comp (F.choose α) = G.choose.flip α from
    LinearMap.congr_fun h β
  apply rationalChowGroup_linearMap_ext hY b
  intro J
  rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY J.1 b J.2]
  obtain ⟨_, _, hS, hs, hf, hd, _⟩ :=
    bigJFixed_product_generator hY hP y x (isTwoCartesian_swap prod) J.1 b J.2
  have e := LinearMap.congr_fun (F.choose_spec.2 J.1 J.2 hS hs hf hd) α
  simp only [LinearMap.flip_apply, LinearMap.comp_apply] at e ⊢
  rw [e, G.choose_spec.1 J.1 J.2 hS hs hf hd, LinearMap.comp_apply, LinearMap.comp_apply,
    rationalChowReindex_properPushforward, rationalChowReindex_trans_apply]

end HodgeAtoms
