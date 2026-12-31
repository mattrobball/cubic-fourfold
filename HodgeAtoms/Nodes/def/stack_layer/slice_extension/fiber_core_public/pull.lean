module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.ext_of_cart
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open scoped Bicategory

noncomputable section

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

universe w w' v₁ u₁

namespace HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C] {S : C}
variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w', w}}

namespace SliceExtension

variable {T T' T'' : C}













/-! ### Pullback along `h : T' ⟶ T` -/


-- Present the library lift at the target's strict-fibre representative,
-- then transport its codomain back to the original object.
set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ g a) ⟶ Over.mk (g a) := Over.homMk h rfl
   let x : F.obj ⟨op (Over.mk (g a))⟩ := (base_eq a).symm ▸ a.1.fiber
   let d := domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (mk_eta a))
     (cartesianLift x f) : d ⟶ Subtype.val a))


/-- Restriction along the chosen Cartesian lifts of the slice. -/
@[blueprint "HodgeAtoms.Stack.SliceExtension.pull"]
abbrev pull (h : T' ⟶ T) : (totalProj F).Fiber T ⥤ (totalProj F).Fiber T' := by
  let obj (a : (totalProj F).Fiber T) : (totalProj F).Fiber T' :=
    ⟨domainCartesianLift ((base_eq a).symm ▸ a.1.fiber)
      (Over.homMk h rfl : Over.mk (h ≫ g a) ⟶ Over.mk (g a)), rfl⟩
  let lift {a b : (totalProj F).Fiber T} (φ : a ⟶ b) : obj a ⟶ obj b :=
    have hφ : (totalProj F).IsHomLift (𝟙 T) φ.1 := φ.2
    @HasFibers.inducedMap C (∫ᶜ F) _ _ (totalProj F) (HasFibers.canonical (totalProj F))
      T' T b.1 (obj a) (obj b) h cartesianLift[h, b]
      (IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj F) h cartesianLift[h, b])
      (cartesianLift[h, a] ≫ φ.1)
      (IsHomLift.comp_lift_id_right (totalProj F) h cartesianLift[h, a] φ.1)
  have fac {a b : (totalProj F).Fiber T} (φ : a ⟶ b) :
      (lift φ).1 ≫ cartesianLift[h, b] = cartesianLift[h, a] ≫ φ.1 := by
    have hφ : (totalProj F).IsHomLift (𝟙 T) φ.1 := φ.2
    exact @HasFibers.inducedMap_comp C (∫ᶜ F) _ _ (totalProj F)
      (HasFibers.canonical (totalProj F)) T' T b.1 (obj a) (obj b) h cartesianLift[h, b]
      (IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj F) h cartesianLift[h, b])
      (cartesianLift[h, a] ≫ φ.1)
      (IsHomLift.comp_lift_id_right (totalProj F) h cartesianLift[h, a] φ.1)
  exact
    { obj := obj
      map := lift
      map_id a := ext_of_cart h cartesianLift[h, a]
        ((fac (𝟙 a)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
      map_comp {a b c} φ ψ := ext_of_cart h cartesianLift[h, c] (by
        change (lift (φ ≫ ψ)).1 ≫ cartesianLift[h, c] = ((lift φ).1 ≫ (lift ψ).1) ≫ cartesianLift[h, c]
        rw [Category.assoc, fac (φ ≫ ψ), fac ψ, ← Category.assoc _ cartesianLift[h, b] ψ.1, fac φ, Category.assoc]
        rfl) }















/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
