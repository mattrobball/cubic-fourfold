module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u

namespace HodgeAtoms

universe v w z r

variable {C : Type u} [Category.{v} C]

/-- A vertical transformation of fixed objects is determined by its identity-test
component, since every other component is obtained by transport along a test arrow. -/
@[blueprint "homotopy_fixed_evaluation_faithful"]
theorem homotopyFixedFiber_evaluate_faithful {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) (U : C) :
    (HomotopyFixedFiber.evaluate ρ A U).Faithful := by
  constructor
  intro L L' α β h
  unfold HomotopyFixedFiber.evaluate HomotopyFixedFiber at *
  have h' : α.1.app (fixedLabelIdentity H U) = β.1.app (fixedLabelIdentity H U) := h
  have hα := α.2
  have hβ := β.2
  let p := (whiskeringRight (FixedLabels H U) A.action.Grothendieck
    (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).obj
      (Pseudofunctor.Grothendieck.forget A.action)
  have hp := (IsHomLift.fac' p (𝟙 (fixedLabelsToAction ρ U)) α.1).trans
    (IsHomLift.fac' p (𝟙 (fixedLabelsToAction ρ U)) β.1).symm
  apply Functor.Fiber.hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  let m : fixedLabelIdentity H U ⟶ X :=
    ⟨(Over.homMk X.base.unop.hom (by simp) : X.base.unop ⟶ Over.mk (𝟙 U)).op, 𝟙 _⟩
  have hb : (α.1.app X).base = (β.1.app X).base := congrArg (fun t => NatTrans.app t X) hp
  have hn : L.1.map m ≫ α.1.app X = L.1.map m ≫ β.1.app X := by
    rw [α.1.naturality, β.1.naturality, h']
  exact @HodgeAtoms.groth_cancel _ _ _ _ _ _ _ _ _ hb
    (HodgeAtoms.action_fiber_isGroupoid A hF (L.1.obj X).base) hn

end HodgeAtoms
