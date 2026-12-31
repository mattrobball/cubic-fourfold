module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `V'` be the reduced image of `W` under `φ`. If the restriction of `φ` to `W` factors
through a closed substack `C`, then `V'` lies in `C`. -/
theorem reducedImage_le_of_factorClosed {B : Scheme.{u}} {X Y : StackOver B}
    (W : IntegralClosedSubstack X) (φ : StackOver.Hom X Y)
    (V' : IntegralClosedSubstack Y)
    (r' : StackOver.Hom (W.W.toStackOver X) (V'.W.toStackOver Y))
    (hcomm' : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V'.W.toStack.toSchPseudofunctor from
          r'.left) ≫
          (show V'.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V'.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from φ.left)))
    (hdense' : @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (C : ClosedSubstack Y.X)
    (r : StackOver.Hom (W.W.toStackOver X) (C.toStackOver Y))
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ C.toStack.toSchPseudofunctor from
          r.left) ≫
          (show C.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (C.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from φ.left))) :
    V'.W ≤ C := by
  let tY : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let tV : TopologicalSpace (dmFiniteTypeProperStacks.points C.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology C.toStack
  let tV' : TopologicalSpace (dmFiniteTypeProperStacks.points V'.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V'.W.toStack
  obtain ⟨i, hi, hmap⟩ := C.exists_isClosedEmbedding_points
  obtain ⟨i', hiEmb, hmap'⟩ := V'.W.exists_isClosedEmbedding_points
  let D : Set (dmFiniteTypeProperStacks.points Y.X) :=
    {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points Y.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          ((r'.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩)}
  have hD' : i' '' {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} = D := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, hmap' ⟨a.S, a.isSpecOfField,
        (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, hmap' ⟨a.S, a.isSpecOfField,
        (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩⟩
  have hDsub : D ⊆ Set.range i := by
    rintro y ⟨a, rfl⟩
    let e : ((show W.W.toStack.toSchPseudofunctor ⟶ V'.W.toStack.toSchPseudofunctor from
        r'.left) ≫
        (show V'.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V'.W.inclusionOver Y).left)) ≅
        ((show W.W.toStack.toSchPseudofunctor ⟶ C.toStack.toSchPseudofunctor from
          r.left) ≫
          (show C.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (C.inclusionOver Y).left)) :=
      (Classical.choice hcomm').trans (Classical.choice hcomm).symm
    have hpt : (show dmFiniteTypeProperStacks.points Y.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          ((r'.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) := by
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      let m : ((V'.W.inclusionOver Y).left.app ⟨op a.S⟩).toFunctor.obj
            ((r'.left.app ⟨op a.S⟩).toFunctor.obj a.x) ⟶
          ((C.inclusionOver Y).left.app ⟨op a.S⟩).toFunctor.obj
            ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x) :=
        (e.hom.as.app ⟨op a.S⟩).toNatTrans.app a.x
      have hm := (Y.X.isGroupoid a.S).all_isIso m
      exact (Y.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso
        (@asIso _ _ _ _ m hm)
    exact ⟨_, (hmap ⟨a.S, a.isSpecOfField,
      (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩).trans hpt.symm⟩
  have hrange' : Set.range i' ⊆ Set.range i := by
    have hclosure : Set.range i' = closure D := by
      apply le_antisymm
      · rw [← hD', ← Set.image_univ, ← hdense'.closure_eq]
        exact image_closure_subset_closure_image hiEmb.continuous
      · exact closure_minimal (hD' ▸ Set.image_subset_range _ _) hiEmb.isClosed_range
    rw [hclosure]
    exact closure_minimal hDsub hi.isClosed_range
  apply ClosedSubstack.le_iff.mpr
  intro T z hz
  refine IntegralClosedSubstack.map_mem_of_fieldPoints V' (V'.W.inclusionOver Y).left C
    (fun a => ?_) T ⟨z, hz⟩
  obtain ⟨q, hq⟩ : i' (show dmFiniteTypeProperStacks.points V'.W.toStack from
      Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range i :=
    hrange' ⟨_, rfl⟩
  induction q using Quot.ind with
  | mk b =>
    exact ClosedSubstack.mem_of_points_eq C ⟨a.S, a.isSpecOfField, a.x.obj⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩
      (by rw [← hmap' a, ← hq]; exact hmap ⟨b.S, b.isSpecOfField, b.x⟩) b.x.property

end HodgeAtoms.Stack
