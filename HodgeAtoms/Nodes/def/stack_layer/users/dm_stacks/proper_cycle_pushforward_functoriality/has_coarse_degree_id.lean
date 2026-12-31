module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties

/-!
# A self-map of `W` over its inclusion has coarse degree one
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `W` be an integral closed substack of a stack `X` over a field `k` and `q : W ⟶ W` a
morphism over `k` whose composite with the inclusion of `W` in `X` is isomorphic to that inclusion.
If `q` has coarse degree `d`, then `d = 1`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_id"]
theorem HasCoarseDegree.eq_one_of_comp_inclusion {k : Type u} [Field k]
    {X : StackOver (Spec (CommRingCat.of k))} {W : IntegralClosedSubstack X}
    {q : StackOver.Hom (W.W.toStackOver X) (W.W.toStackOver X)} {d : ℕ}
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
        q.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        (W.W.inclusionOver X).left)))
    (hq : HasCoarseDegree W W q d) : d = 1 := by
  have hid : HasCoarseDegree W W (𝟙 (W.W.toStackOver X).toOver) 1 := by
    unfold HasCoarseDegree
    refine ⟨(selectedCoarseDenseAffineOpen X W).2.2.1, (selectedCoarseDenseAffineOpen X W).2.2.1,
      𝟙 _, (selectedCoarseDenseAffineOpen_properties X W).2.2,
      (selectedCoarseDenseAffineOpen_properties X W).2.2, inferInstance,
      𝟙 _, (selectedCoarseDenseAffineOpen X W).2.2.2.1, (selectedCoarseDenseAffineOpen X W).2.2.2.1,
      ?_, ?_, (selectedCoarseDenseAffineOpen_properties X W).1,
      (selectedCoarseDenseAffineOpen_properties X W).2.1,
      (selectedCoarseDenseAffineOpen_properties X W).1,
      (selectedCoarseDenseAffineOpen_properties X W).2.1,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.1,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.2,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.1,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
    · refine Function.Surjective.denseRange fun x => ⟨x, ?_⟩
      exact pointsMap_id _ x
    · exact ⟨(Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Pseudofunctor.ofPresheafMapId.{u + 1} _) ≪≫ ρ_ _ ≪≫ (λ_ _).symm).hom.as⟩
    · simp
    · have := (selectedCoarseDenseAffineOpen_properties X W).2.2
      rw [Scheme.Hom.functionFieldMap_id]
      exact Module.finrank_self _
  refine HasCoarseDegree.unique (q' := 𝟙 (W.W.toStackOver X).toOver) ?_ hq hid
  exact ⟨hcomm.some ≪≫ (λ_ _).symm⟩

end HodgeAtoms.Stack
