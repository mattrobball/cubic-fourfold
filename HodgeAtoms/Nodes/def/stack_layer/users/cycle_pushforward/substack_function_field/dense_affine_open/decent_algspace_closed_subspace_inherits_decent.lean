module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algspace_qc_of_closed_immersion_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_presheaf_mono

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A closed subspace of a decent algebraic space is decent. -/
@[blueprint "decent_algspace_closed_subspace_inherits_decent"]
theorem decentAlgSpace_closedSubspace_inheritsDecent
    {Z M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (hDecent : decentAlgebraicSpace M) (i : Z.obj ⟶ M.obj)
    (hi : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion i) :
    decentAlgebraicSpace Z := by
  intro x K hK α hx
  obtain ⟨p, hp⟩ := hx
  obtain ⟨a, ha⟩ := Points.exists_rep p
  have hp' : Points.map (homOfStrongTrans α) (Points.mk a) = x := by
    rw [← ha] at hp
    exact hp
  let γ : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (ofAlgSpace M) :=
    HodgeAtoms.Stack.ofPresheafHom (homOfStrongTrans α ≫ i)
  have hγ : homOfStrongTrans γ = homOfStrongTrans α ≫ i := rfl
  have himage : ∃ p : Points (yoneda.obj (Spec (.of K))),
      Points.map (homOfStrongTrans γ) p = Points.map i x := by
    refine ⟨Points.mk a, ?_⟩
    calc
      Points.map (homOfStrongTrans γ) (Points.mk a) =
          Points.map i (Points.map (homOfStrongTrans α) (Points.mk a)) := by
        rw [hγ]
        simp only [Points.map_mk]
        rfl
      _ = Points.map i x := congrArg (Points.map i) hp'
  have hqc : dmFiniteTypeProperStacks.IsQuasiCompactStackHom γ :=
    hDecent (Points.map i x) K γ himage
  have : Mono i := closedImmersionPresheaf_mono i hi
  exact decentAlgSpace_qcOfClosedImmersionComp i α hγ hqc

end HodgeAtoms.Stack
