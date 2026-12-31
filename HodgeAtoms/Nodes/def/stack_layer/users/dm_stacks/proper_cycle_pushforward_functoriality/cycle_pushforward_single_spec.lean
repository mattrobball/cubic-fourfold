module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree

/-!
# The value of proper pushforward on a generator
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a proper morphism `p : X ⟶ Y` over a field and a generator `[W]` of the rational `k`-cycles
of `X`, there are an integral closed substack `V` of `Y`, a proper morphism `r : W ⟶ V` over the
field with dense image on points whose composite with the inclusion of `V` is isomorphic to the
inclusion of `W` followed by `p`, and a coarse degree `d` of `r`, such that `p_*[W]` is
`d · e(V) / e(W) · [V]` when `V` has dimension `k` and `0` otherwise. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec"]
theorem cyclePushforward_single_spec {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (w : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    ∃ (V : IntegralClosedSubstack Y)
      (r : StackOver.Hom (w.1.W.toStackOver X) (V.W.toStackOver Y)) (d : ℕ),
      IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X w.1)
        (closedSubstack_inherits_stack_properties Y V) r ∧
      Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          r.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show w.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (w.1.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)) ∧
      @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
      HasCoarseDegree w.1 V r d ∧
      (∀ h : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
        cyclePushforward hX hY p hp k (Finsupp.single w 1) =
          Finsupp.single ⟨V, h⟩ ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
            (genericStabilizerOrder X w.1 : ℚ))) ∧
      (¬ (V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) →
        cyclePushforward hX hY p hp k (Finsupp.single w 1) = 0) := by
  classical
  obtain ⟨W, hw⟩ := w
  let V := Classical.choose (reducedImageFactorization hX hY p hp W)
  let r := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))
  let σ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (reducedImageFactorization hX hY p hp W))))
  let D := compatibleDenseAffineOpens W V r σ.1 σ.2.2
  let A := Classical.choose D
  let B := Classical.choose (Classical.choose_spec D)
  let g : A ⟶ B := Classical.choose (Classical.choose_spec (Classical.choose_spec D))
  have hA : AlgebraicGeometry.IsIntegral A :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).1
  have hB : AlgebraicGeometry.IsIntegral B :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.1
  have hg : IsDominant g :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.2.1
  let := hA
  let := hB
  let := hg
  let : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  refine ⟨V, r, Module.finrank B.functionField A.functionField, σ.1, σ.2.1, σ.2.2, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, f, jA, jB, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))
    exact ⟨A, B, g, hA, hB, hg, f, jA, jB, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩
  · intro h
    rw [cyclePushforward_eq]
    simp only [Finsupp.linearCombination_single, one_smul]
    rw [dite_eq_left h]
  · intro h
    rw [cyclePushforward_eq]
    simp only [Finsupp.linearCombination_single, one_smul]
    rw [dite_eq_right h]

end HodgeAtoms.Stack
