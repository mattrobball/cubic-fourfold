module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- Push forward both factors through a product tower. The total projection may
be specified separately up to a 2-isomorphism. -/
theorem bigJFixed_product_proper_both {K : Type} [Field K]
    {X Y V W P Q U : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hV : IsSeparatedDMFiniteType V) (hW : IsSeparatedDMFiniteType W)
    (hP : IsSeparatedDMFiniteType P) (hQ : IsSeparatedDMFiniteType Q)
    (hU : IsSeparatedDMFiniteType U)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (v : StackOver.Hom Q V) (z : StackOver.Hom Q Y)
    (v' : StackOver.Hom U V) (w : StackOver.Hom U W)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (vz : IsTwoCartesian v.left z.left V.toBase Y.toBase)
    (vw : IsTwoCartesian v'.left w.left V.toBase W.toBase)
    (f : StackOver.Hom V X) (g : StackOver.Hom W Y)
    (p : StackOver.Hom Q P) (q : StackOver.Hom U Q) (m : StackOver.Hom U P)
    (cp : IsTwoCartesian v.left p.left f.left x.left)
    (cq : IsTwoCartesian w.left q.left g.left z.left)
    (ez : (p.left ≫ y.left : Q.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ z.left)
    (ev : (q.left ≫ v.left : U.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor) ≅ v'.left)
    (em : (q.left ≫ p.left : U.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ m.left)
    (hf : IsProperMorphismDMStacks hV hX f) (hg : IsProperMorphismDMStacks hW hY g)
    (hm : IsProperMorphismDMStacks hU hP m)
    (a b : ℤ) (α : rationalChowGroup V.X a) (β : rationalChowGroup W.X b) :
    chowProperPushforward K (a+b) hU hP m hm
      ((bigJFixed_chow_product hV hW hU v' w vw a b).exists.choose α β) =
    (bigJFixed_chow_product hX hY hP x y xy a b).exists.choose
      (chowProperPushforward K a hV hX f hf α)
      (chowProperPushforward K b hW hY g hg β) := by
  have hp := isProperMorphismDMStacks_of_isTwoCartesian hV hX hQ hP hf cp
  have hq := isProperMorphismDMStacks_of_isTwoCartesian hW hY hU hQ hg cq
  let β' := chowProperPushforward K b hW hY g hg β
  have h₁ := bigJFixed_product_proper hX hV hY hP hQ x y v z xy vz p f cp ez hp hf a b α β'
  have h₂ := bigJFixed_product_proper hY hW hV hQ hU z v w v' (isTwoCartesian_swap vz)
    (isTwoCartesian_swap vw) q g cq ev hq hg b a β α
  have swap := bigJFixed_product_swap hW hV hU w v' (isTwoCartesian_swap vw) b a β α
  have swap' := bigJFixed_product_swap hY hV hQ z v (isTwoCartesian_swap vz) b a β' α
  rw [chowProperPushforward_comp_eq_of_iso hU hQ hP q p m hq hp hm ⟨em⟩,
    LinearMap.comp_apply, ← h₁, ← swap, ← rationalChowReindex_properPushforward, h₂, swap']

end HodgeAtoms
