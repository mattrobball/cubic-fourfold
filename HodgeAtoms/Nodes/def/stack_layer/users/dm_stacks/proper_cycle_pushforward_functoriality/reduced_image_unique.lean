module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

/-!
# The reduced image of an integral closed substack is unique
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `W`, `V`, `V'` be integral closed substacks of stacks `X`, `Y`, `Y` over `B`, and let
`r : W ⟶ V`, `r' : W ⟶ V'` be morphisms over `B`, each with dense image on point spaces, whose
composites with the inclusions into `Y` are isomorphic. Then `V = V'`: a reduced closed substack is
determined by its closed set of points. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique"]
theorem reducedImage_unique {B : Scheme.{u}} {X Y : StackOver B}
    (W : IntegralClosedSubstack X) (V V' : IntegralClosedSubstack Y)
    (r : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (r' : StackOver.Hom (W.W.toStackOver X) (V'.W.toStackOver Y))
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
        r.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ V'.W.toStack.toSchPseudofunctor from r'.left) ≫
        (show V'.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V'.W.inclusionOver Y).left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdense' : @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    V = V' := by
  let tY : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let tV : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let tV' : TopologicalSpace (dmFiniteTypeProperStacks.points V'.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  obtain ⟨i, hi, hi'⟩ := V.W.exists_isClosedEmbedding_points
  obtain ⟨i', hj, hj'⟩ := V'.W.exists_isClosedEmbedding_points
  -- the common image of the field points of `W` in `|Y|`
  let D : Set (dmFiniteTypeProperStacks.points Y.X) :=
    {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points Y.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩)}
  have hD : i '' {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points V.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} = D := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, hi' ⟨a.S, a.isSpecOfField, _⟩⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, hi' ⟨a.S, a.isSpecOfField, _⟩⟩
  have hD' : i' '' {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} = D := by
    obtain ⟨e⟩ := hcomm
    have hpt : ∀ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, ((r'.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) := by
      intro a
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      let m : ((V'.W.inclusionOver Y).left.app ⟨op a.S⟩).toFunctor.obj
            ((r'.left.app ⟨op a.S⟩).toFunctor.obj a.x) ⟶
          ((V.W.inclusionOver Y).left.app ⟨op a.S⟩).toFunctor.obj
            ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x) :=
        (e.inv.as.app ⟨op a.S⟩).toNatTrans.app a.x
      have hm := (Y.X.isGroupoid a.S).all_isIso m
      exact (Y.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso (@asIso _ _ _ _ m hm)
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (hj' ⟨a.S, a.isSpecOfField, _⟩).trans (hpt a)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, (hj' ⟨a.S, a.isSpecOfField, _⟩).trans (hpt a)⟩
  have hrange : Set.range i = closure D := by
    apply le_antisymm
    · rw [← hD, ← Set.image_univ, ← hdense.closure_eq]
      exact image_closure_subset_closure_image hi.continuous
    · exact closure_minimal (hD ▸ Set.image_subset_range _ _) hi.isClosed_range
  have hrange' : Set.range i' = closure D := by
    apply le_antisymm
    · rw [← hD', ← Set.image_univ, ← hdense'.closure_eq]
      exact image_closure_subset_closure_image hj.continuous
    · exact closure_minimal (hD' ▸ Set.image_subset_range _ _) hj.isClosed_range
  have hle : ∀ (V₁ V₂ : IntegralClosedSubstack Y)
      (i₁ : dmFiniteTypeProperStacks.points V₁.W.toStack → dmFiniteTypeProperStacks.points Y.X)
      (i₂ : dmFiniteTypeProperStacks.points V₂.W.toStack → dmFiniteTypeProperStacks.points Y.X),
      (∀ a : StackFieldPoint V₁.W.toStack.toSchPseudofunctor,
        i₁ (show dmFiniteTypeProperStacks.points V₁.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)) →
      (∀ a : StackFieldPoint V₂.W.toStack.toSchPseudofunctor,
        i₂ (show dmFiniteTypeProperStacks.points V₂.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)) →
      Set.range i₁ = Set.range i₂ → V₁.W ≤ V₂.W := by
    intro V₁ V₂ i₁ i₂ h₁ h₂ hr
    apply ClosedSubstack.le_iff.mpr
    intro T z hz
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V₁ (V₁.W.inclusionOver Y).left V₂.W
      (fun a => ?_) T ⟨z, hz⟩
    obtain ⟨q, hq⟩ : i₁ (show dmFiniteTypeProperStacks.points V₁.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range i₂ := hr ▸ ⟨_, rfl⟩
    induction q using Quot.ind with
    | mk b =>
      exact ClosedSubstack.mem_of_points_eq V₂.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ (by rw [← h₁ a, ← hq]; exact h₂ ⟨b.S, b.isSpecOfField, b.x⟩) b.x.property
  have hW : V.W = V'.W :=
    le_antisymm (hle V V' i i' hi' hj' (hrange.trans hrange'.symm))
      (hle V' V i' i hj' hi' (hrange'.trans hrange.symm))
  clear hle hrange hrange' hD hD' hdense hdense' hcomm hi' hj' hi hj
  obtain ⟨s₁, f₁, d₁, W₁, irr₁, ex₁, red₁, dim₁, hdim₁⟩ := V
  obtain ⟨s₂, f₂, d₂, W₂, irr₂, ex₂, red₂, dim₂, hdim₂⟩ := V'
  simp only at hW
  subst hW
  obtain ⟨U, p, he, hs⟩ := ex₁
  obtain rfl : dim₁ = dim₂ := (hdim₁ U p he hs).symm.trans (hdim₂ U p he hs)
  rfl

end HodgeAtoms.Stack
