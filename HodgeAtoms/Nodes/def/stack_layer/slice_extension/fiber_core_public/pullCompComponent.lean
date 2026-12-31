module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.cart_comp_isStronglyCartesian

public section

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












/-- For composable `h : T' ⟶ T` and `h' : T'' ⟶ T'`, and `a` in the strict fibre of
`totalProj F` over `T`, the isomorphism in the strict fibre over `T''` from the
restriction of `a` along `h' ≫ h` to the restriction along `h'` of its restriction
along `h`. It compares the chosen Cartesian lift of `h' ≫ h` with the composite of
the chosen Cartesian lifts of `h` and of `h'`. -/
def pullCompComponent (h : T' ⟶ T) (h' : T'' ⟶ T') (a : (totalProj F).Fiber T) :
    (pull (h' ≫ h)).obj a ≅ (pull h').obj ((pull h).obj a) := by
  haveI := cart_comp_isStronglyCartesian h h' a
  let e := IsCartesian.domainUniqueUpToIso (totalProj F) (h' ≫ h)
    (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a]) cartesianLift[h' ≫ h, a]
  have hHom : (totalProj F).IsHomLift (𝟙 T'') e.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift (totalProj F) (h' ≫ h)
      (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a]) cartesianLift[h' ≫ h, a]
  exact @HasFibers.Fib.isoMk C (∫ᶜ F) _ _ (totalProj F)
    (HasFibers.canonical (totalProj F)) T''
    ((pull (h' ≫ h)).obj a) ((pull h').obj ((pull h).obj a)) e hHom





/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
