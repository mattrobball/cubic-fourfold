module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a proper section `σ : X → Y` of a proper morphism `q : Y → X` over a field `K`
(`q ∘ σ` is 2-isomorphic to the identity of `X`), the composite rational Chow pushforward
`q_* ∘ σ_*` is the identity of `CH_k(X)_Q`. -/
@[blueprint "HodgeAtoms.Stack.chowProperPushforward_section_projection"]
theorem chowProperPushforward_section_projection
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom Y X) (σ : StackOver.Hom X Y)
    (hq : IsProperMorphismDMStacks hY hX q) (hσ : IsProperMorphismDMStacks hX hY σ)
    (hiso : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from σ.left) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from q.left)) ≅
        𝟙 X.X.toSchPseudofunctor))
    (k : ℤ) :
    (chowProperPushforward K k hY hX q hq).comp (chowProperPushforward K k hX hY σ hσ) =
      LinearMap.id := by
  have hid : IsProperMorphismDMStacks hX hX (𝟙 (StackOver.toOver X)) := dmStackProperIdentity X hX
  have hiso' : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from σ.left) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from q.left)) ≅
        (show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor
          from (𝟙 (StackOver.toOver X) : StackOver.Hom X X).left)) := hiso
  have h := chowProperPushforward_comp_eq_of_iso (K := K) hX hY hX σ q
    (𝟙 (StackOver.toOver X)) hσ hq hid hiso' k
  have hid2 : chowProperPushforward K k hX hX (𝟙 (StackOver.toOver X)) hid = LinearMap.id :=
    (chowProperPushforward_id (K := K) k hX).2
  exact h.symm.trans hid2

/-- Pointwise form: pushforward along `σ` followed by pushforward along `q` is the identity on
`CH_k(X)_Q`. -/
@[blueprint "HodgeAtoms.Stack.chowProperPushforward_section_projection_apply"]
theorem chowProperPushforward_section_projection_apply
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom Y X) (σ : StackOver.Hom X Y)
    (hq : IsProperMorphismDMStacks hY hX q) (hσ : IsProperMorphismDMStacks hX hY σ)
    (hiso : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from σ.left) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from q.left)) ≅
        𝟙 X.X.toSchPseudofunctor))
    (k : ℤ) (α : rationalChowGroup X.X k) :
    chowProperPushforward K k hY hX q hq (chowProperPushforward K k hX hY σ hσ α) = α := by
  have h := chowProperPushforward_section_projection hX hY q σ hq hσ hiso k
  exact LinearMap.congr_fun h α

end HodgeAtoms.Stack
