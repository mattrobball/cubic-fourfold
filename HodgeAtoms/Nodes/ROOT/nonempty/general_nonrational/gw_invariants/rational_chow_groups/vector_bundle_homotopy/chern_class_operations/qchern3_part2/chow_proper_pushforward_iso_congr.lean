module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward on rational Chow groups is invariant under 2-isomorphism of the
underlying morphism of stacks: if `f` and `g` are 2-isomorphic morphisms `X ⟶ Y` of stacks in
groupoids, then `f_* = g_*` on `CH_k(X)_ℚ`. -/
@[blueprint "chowProperPushforward_iso_congr"]
theorem chowProperPushforward_iso_congr
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (k : ℤ) (f g : StackOver.Hom X Y)
    (hf : IsProperMorphismDMStacks hX hY f) (hg : IsProperMorphismDMStacks hX hY g)
    (e : Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from f.left) ≅
      (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))) :
    chowProperPushforward K k hX hY f hf = chowProperPushforward K k hX hY g hg := by
  obtain ⟨e⟩ := e
  have hid : IsProperMorphismDMStacks hY hY (𝟙 (StackOver.toOver Y)) :=
    dmStackProperIdentity Y hY
  have hiso : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from f.left) ≫
        𝟙 Y.X.toSchPseudofunctor) ≅
      (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left)) :=
    ⟨(Bicategory.rightUnitor _).trans e⟩
  have h := chowProperPushforward_comp_eq_of_iso hX hY hY f (𝟙 (StackOver.toOver Y)) g hf hid hg hiso k
  have hidEq : chowProperPushforward K k hY hY (𝟙 (StackOver.toOver Y)) hid = LinearMap.id :=
    (chowProperPushforward_id K k hY).2
  rw [h, hidEq]
  simp

end HodgeAtoms.Stack
