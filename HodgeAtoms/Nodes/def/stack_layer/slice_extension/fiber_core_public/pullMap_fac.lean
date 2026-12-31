module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull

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






@[reassoc (attr := simp)]
lemma pullMap_fac (h : T' ⟶ T) {a b : (totalProj F).Fiber T} (φ : a ⟶ b) :
    ((pull h).map φ).1 ≫ cartesianLift[h, b] = cartesianLift[h, a] ≫ φ.1 := by
  have hφ : (totalProj F).IsHomLift (𝟙 T) φ.1 := φ.2
  exact @HasFibers.inducedMap_comp C (∫ᶜ F) _ _ (totalProj F)
    (HasFibers.canonical (totalProj F)) T' T b.1 ((pull h).obj a) ((pull h).obj b) h cartesianLift[h, b]
    (IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj F) h cartesianLift[h, b])
    (cartesianLift[h, a] ≫ φ.1)
    (IsHomLift.comp_lift_id_right (totalProj F) h cartesianLift[h, a] φ.1)











/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
