module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative
import Mathlib.CategoryTheory.Limits.Final.Type

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.rationalSectionRepresentative

universe u v

variable {X : StackInGroupoids.{u}}
  {F : SheafOfModules.{v} (structureSheaf X.toSchPseudofunctor)}

/-- Restrict the compatible section family to a smaller dense open. -/
def restrict (r : rationalSectionRepresentative X F)
    (B : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s})
    (h : B.val ⊆ r.denseOpen.val) : rationalSectionRepresentative X F :=
  rationalSectionRepresentative.mk B
    ((ObjectProperty.ιOfLE (fun _ hV T g t => h (hV T g t))).op.sectionsPrecomp r.sectionData)

/-- Restriction has the chosen smaller dense open as its domain. -/
theorem restrict_denseOpen (r : rationalSectionRepresentative X F)
    (B : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s})
    (h : B.val ⊆ r.denseOpen.val) : (r.restrict B h).denseOpen = B := by
  unfold restrict
  rfl

/-- The restricted family takes the original value at the included étale object. -/
theorem restrict_apply (r : rationalSectionRepresentative X F)
    (B : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s})
    (h : B.val ⊆ r.denseOpen.val) (V : denseOpenEtaleSubcategory X B) :
    (r.restrict B h).sectionData.val
        (op ⟨V.obj, fun T g t => by
          rw [r.restrict_denseOpen B h]
          exact V.property T g t⟩) =
      r.sectionData.val (op ⟨V.obj, fun T g t => h (V.property T g t)⟩) := by
  unfold restrict
  rfl

end HodgeAtoms.Stack.rationalSectionRepresentative
