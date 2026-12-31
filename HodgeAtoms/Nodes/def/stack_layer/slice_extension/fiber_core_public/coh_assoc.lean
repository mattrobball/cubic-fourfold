module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp_hom_app
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp_inv_app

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

















/-! ### The three coherence axioms, componentwise -/

variable {T₀ T₁ T₂ T₃ : C}

lemma coh_assoc (h₁ : T₁ ⟶ T₀) (h₂ : T₂ ⟶ T₁) (h₃ : T₃ ⟶ T₂) (a : (totalProj F).Fiber T₀) :
    ((pullComp (h₂ ≫ h₁) h₃).hom.app a) ≫
      (pull h₃).map ((pullComp h₁ h₂).hom.app a) ≫
      ((pullComp h₂ h₃).inv.app ((pull h₁).obj a)) ≫
      ((pullComp h₁ (h₃ ≫ h₂)).inv.app a) =
    eqToHom (by rw [Category.assoc]) := by
  erw [pullComp_hom_app (h₂ ≫ h₁) h₃ a, pullComp_hom_app h₁ h₂ a,
    pullComp_inv_app h₂ h₃ ((pull h₁).obj a), pullComp_inv_app h₁ (h₃ ≫ h₂) a]
  exact ext_of_cart ((h₃ ≫ h₂) ≫ h₁) cartesianLift[(h₃ ≫ h₂) ≫ h₁, a] (by
    erw [comp_val, comp_val, comp_val, eqToHom_val]
    simp only [Category.assoc]
    erw [pullCompComponent_inv_fac h₁ (h₃ ≫ h₂) a,
      pullCompComponent_inv_fac_assoc h₂ h₃ ((pull h₁).obj a),
      pullMap_fac_assoc h₃ (pullCompComponent h₁ h₂ a).hom,
      pullCompComponent_hom_fac h₁ h₂ a,
      pullCompComponent_hom_fac (h₂ ≫ h₁) h₃ a]
    exact (eqToHom_cart (Category.assoc h₃ h₂ h₁).symm a).symm)



end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
