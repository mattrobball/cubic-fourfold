module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_data

public section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck (comp_const)

namespace HodgeAtoms.Stack

universe v

/-- Shrink the fibres and reconstruct a small-valued diagram strictly over the original base. -/
theorem normalSmallSliceModel {C : Type 1} [Category.{v} C]
    (Y : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2})
    (h : ∀ U : C, EssentiallySmall.{0} (Y.obj ⟨op U⟩)) :
    ∃ (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 1})
      (e : G.CoGrothendieck ≌ Y.CoGrothendieck),
      e.functor ⋙ Pseudofunctor.CoGrothendieck.forget Y =
        Pseudofunctor.CoGrothendieck.forget G := by
  let p := Pseudofunctor.CoGrothendieck.forget Y
  have hf : ∀ U : C, EssentiallySmall.{0} (p.Fiber U) := fun U =>
    (essentiallySmall_congr (Functor.Fiber.inducedFunctor (comp_const Y U)).asEquivalence).mp (h U)
  obtain ⟨E, _, q, e, hq, hs, he⟩ := fiberedCategory_smallTotalModel hf
  have := hq
  obtain ⟨G, i, hi⟩ := fiberedCategory_hasPseudofunctor q hs
  exact ⟨G, i.trans e, (Functor.assoc i.functor e.functor p).trans
    ((congrArg (fun r : E ⥤ C => i.functor ⋙ r) he).trans hi)⟩

end HodgeAtoms.Stack
