module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The point of `|A|` underlying a point of `|ofAlgSpace A|`. -/
@[blueprint "HodgeAtoms.Stack.stackToAlgSpacePoint"]
noncomputable def stackToAlgSpacePoint (A : AlgSpace.{u})
    (p : dmFiniteTypeProperStacks.points (ofAlgSpace A)) : Points A.obj :=
  Quot.liftOn p (fun a => (Points.mk ⟨a.S, a.isSpecOfField, pt A.obj a.x⟩ : Points A.obj)) (by
    intro a b ⟨L, hL, i, j, ⟨e⟩⟩
    exact Points.sound ⟨L, hL, i, j, by
      have := (hom_eq A.obj e.hom).symm
      erw [pt_map, pt_map] at this
      exact this.symm⟩)


/-- The point of `|h_T|` underlying the class of a field-valued object of the scheme stack `h_T`
is the class of the corresponding field-valued point of the scheme `T`. -/
@[blueprint "HodgeAtoms.Stack.stackToAlgSpacePoint_schemeStack_mk"]
theorem stackToAlgSpacePoint_schemeStack_mk (T S : Scheme.{u}) (hS : IsSpecOfField S)
    (M : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩) :
    stackToAlgSpacePoint (AlgSpace.ofScheme.obj T) (Quot.mk _ ⟨S, hS, M⟩ :
      StackPoints (schemeStack T)) =
      (Points.mk ⟨S, hS, pt (yoneda.obj T) M⟩ : Points (yoneda.obj T)) := by
  unfold stackToAlgSpacePoint
  exact Quot.liftOn_mk _ _ _

/-- The point of `|A|` underlying the class of a field-valued object of the stack of `A` is the
class of the corresponding field-valued point of `A`. -/
@[blueprint "HodgeAtoms.Stack.stackToAlgSpacePoint_mk"]
theorem stackToAlgSpacePoint_mk (A : AlgSpace.{u}) (S : Scheme.{u}) (hS : IsSpecOfField S)
    (M : (ofAlgSpace A).toSchPseudofunctor.obj ⟨op S⟩) :
    stackToAlgSpacePoint A (Quot.mk _ ⟨S, hS, M⟩ : StackPoints (ofAlgSpace A)) =
      (Points.mk ⟨S, hS, pt A.obj M⟩ : Points A.obj) := by
  unfold stackToAlgSpacePoint
  exact Quot.liftOn_mk _ _ _

end HodgeAtoms.Stack
