module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

/-! # Proper push-forward around a square of stacks -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Around a square of proper maps of separated finite type Deligne–Mumford stacks over a field that
commutes up to isomorphism, the two composite push-forwards on rational Chow groups agree. -/
theorem chowProperPushforward_square_of_iso {K : Type u} [Field K]
    {A B C D : StackOver (Spec (CommRingCat.of K))}
    (hA : IsSeparatedDMFiniteType A) (hB : IsSeparatedDMFiniteType B)
    (hC : IsSeparatedDMFiniteType C) (hD : IsSeparatedDMFiniteType D)
    (f : StackOver.Hom A B) (g : StackOver.Hom B D) (h : StackOver.Hom A C) (k : StackOver.Hom C D)
    (hf : IsProperMorphismDMStacks hA hB f) (hg : IsProperMorphismDMStacks hB hD g)
    (hh : IsProperMorphismDMStacks hA hC h) (hk : IsProperMorphismDMStacks hC hD k)
    (hiso : Nonempty (((show A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor from f.left) ≫
        (show B.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from g.left)) ≅
      ((show A.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor from h.left) ≫
        (show C.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from k.left)))) (n : ℤ) :
    (chowProperPushforward K n hB hD g hg).comp (chowProperPushforward K n hA hB f hf) =
      (chowProperPushforward K n hC hD k hk).comp (chowProperPushforward K n hA hC h hh) := by
  let fg : StackOver.Hom A D := (show A.toOver ⟶ D.toOver from f ≫ g)
  have hfg : IsProperMorphismDMStacks hA hD fg := dmStackProperComposition hA hB hD f g hf hg
  exact (chowProperPushforward_comp_eq_of_iso hA hB hD f g fg hf hg hfg ⟨Iso.refl _⟩ n).symm.trans
    (chowProperPushforward_comp_eq_of_iso hA hC hD h k fg hh hk hfg (hiso.map Iso.symm) n)

end HodgeAtoms.Stack
