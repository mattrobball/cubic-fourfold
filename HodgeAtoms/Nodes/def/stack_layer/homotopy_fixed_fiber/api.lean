module

public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms.HomotopyFixedFiber

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
variable (ρ : H ⟶ G) {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
variable (A : CoherentGroupPresheafAction G F) (U : C)

/-- Read off the lifting functor on objects and the vertical natural transformation on morphisms. -/
def inclusion : HomotopyFixedFiber ρ A U ⥤ (FixedLabels H U ⥤ A.action.Grothendieck) := by
  unfold HomotopyFixedFiber
  exact Fiber.fiberInclusion (S := fixedLabelsToAction ρ U)

/-- A functor projecting to the fixed label functor defines a coherent fixed lift. -/
def mk (L : FixedLabels H U ⥤ A.action.Grothendieck)
    (hL : L ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U) :
    HomotopyFixedFiber ρ A U := by
  unfold HomotopyFixedFiber
  exact Fiber.mk hL

/-- Reading the functor of a lift constructed from `L` returns `L`. -/
@[simp]
theorem inclusion_obj_mk (L : FixedLabels H U ⥤ A.action.Grothendieck)
    (hL : L ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U) :
    (inclusion ρ A U).obj (mk ρ A U L hL) = L := by
  rfl

/-- Postcomposition with the action projection is constant at the fixed label functor. -/
theorem inclusion_comp_eq_const :
    inclusion ρ A U ⋙ (Functor.whiskeringRight (FixedLabels H U) _ _).obj
        (Pseudofunctor.Grothendieck.forget A.action) =
      (Functor.const (HomotopyFixedFiber ρ A U)).obj (fixedLabelsToAction ρ U) := by
  unfold inclusion HomotopyFixedFiber
  exact Fiber.fiberInclusion_comp_eq_const

end HodgeAtoms.HomotopyFixedFiber

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C]

/-- The loop arrow at the identity label object over `U` with identity base component and
group-label component `t`. -/
def fixedLabelLoop (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) (t : H.obj (op U)) :
    fixedLabelIdentity H U ⟶ fixedLabelIdentity H U := by
  unfold fixedLabelIdentity
  exact ⟨𝟙 _, t⟩

/-- The base component of `fixedLabelLoop H U t` is the identity morphism. -/
theorem fixedLabelLoop_base (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) (t : H.obj (op U)) :
    (fixedLabelLoop H U t).base = 𝟙 (fixedLabelIdentity H U).base := by
  unfold fixedLabelLoop fixedLabelIdentity
  rfl

/-- The fibre component of `fixedLabelLoop H U t` is heterogeneously equal to `t`. -/
theorem fixedLabelLoop_fiber_heq (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) (t : H.obj (op U)) :
    HEq (fixedLabelLoop H U t).fiber t := by
  unfold fixedLabelLoop fixedLabelIdentity
  exact HEq.rfl

end HodgeAtoms
