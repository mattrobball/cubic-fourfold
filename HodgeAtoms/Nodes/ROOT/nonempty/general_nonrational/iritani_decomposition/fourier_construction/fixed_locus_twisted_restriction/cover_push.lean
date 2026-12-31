module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `e : G ⟶ B` be an equivalence. Every Chow class on `B` has a lift to `G` with the same
pushforwards along two proper maps out of `B`, the second after a change of degree. -/
theorem bigJFixed_cover_push {G B Q Z : StackOver (Spec (CommRingCat.of ℂ))}
    (hG : IsSeparatedDMFiniteType G) (hB : IsSeparatedDMFiniteType B)
    (hQ : IsSeparatedDMFiniteType Q) (hZ : IsSeparatedDMFiniteType Z)
    (e : StackOver.Hom G B) (he : e.left.IsFiberwiseEquiv)
    (j : StackOver.Hom B Q) (q : StackOver.Hom B Z)
    (i : StackOver.Hom G Q) (g : StackOver.Hom G Z)
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := G.X.toSchPseudofunctor)
      (G := Q.X.toSchPseudofunctor)) (e.left.vcomp j.left) i.left)
    (β : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := G.X.toSchPseudofunctor)
      (G := Z.X.toSchPseudofunctor)) (e.left.vcomp q.left) g.left)
    (pe : IsProperMorphismDMStacks hG hB e) (pj : IsProperMorphismDMStacks hB hQ j)
    (pq : IsProperMorphismDMStacks hB hZ q) (pi : IsProperMorphismDMStacks hG hQ i)
    (pg : IsProperMorphismDMStacks hG hZ g)
    {k l : ℤ} (hk : k = l) (x : rationalChowGroup B.X k) :
    ∃ y : rationalChowGroup G.X k,
      chowProperPushforward ℂ k hG hQ i pi y = chowProperPushforward ℂ k hB hQ j pj x ∧
      chowProperPushforward ℂ l hG hZ g pg (rationalChowReindex hk y) =
        chowProperPushforward ℂ l hB hZ q pq (rationalChowReindex hk x) := by
  obtain ⟨y, hy⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv hG hB e he k).2 x
  refine ⟨y, ?_, ?_⟩
  · rw [chowProperPushforward_comp_eq_of_iso hG hB hQ e j i pe pj pi ⟨α⟩ k,
      LinearMap.comp_apply, hy]
  · rw [chowProperPushforward_comp_eq_of_iso hG hB hZ e q g pe pq pg ⟨β⟩ l,
      LinearMap.comp_apply, chowProperPushforward_reindex hG hB e pe hk y, hy]

end HodgeAtoms.Stack
