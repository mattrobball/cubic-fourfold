module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent
import all HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent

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












@[reassoc]
lemma pullCompComponent_hom_fac (h : T' ⟶ T) (h' : T'' ⟶ T') (a : (totalProj F).Fiber T) :
    (pullCompComponent h h' a).hom.1 ≫ cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a] = cartesianLift[h' ≫ h, a] := by
  have := cart_comp_isStronglyCartesian h h' a
  let e := IsCartesian.domainUniqueUpToIso (totalProj F) (h' ≫ h)
    (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a]) cartesianLift[h' ≫ h, a]
  have hHom : (totalProj F).IsHomLift (𝟙 T'') e.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift (totalProj F) (h' ≫ h)
      (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a]) cartesianLift[h' ≫ h, a]
  letI := HasFibers.canonical (totalProj F)
  have hMap : (Fiber.fiberInclusion (p := totalProj F) (S := T'')).map
      (@HasFibers.Fib.homMk C (∫ᶜ F) _ _ (totalProj F)
        (HasFibers.canonical (totalProj F)) T''
        ((pull (h' ≫ h)).obj a) ((pull h').obj ((pull h).obj a)) e.hom hHom) = e.hom :=
    @HasFibers.Fib.map_homMk C (∫ᶜ F) _ _ (totalProj F)
      (HasFibers.canonical (totalProj F)) T''
      ((pull (h' ≫ h)).obj a) ((pull h').obj ((pull h).obj a)) e.hom hHom
  have hVal : (pullCompComponent h h' a).hom.1 = e.hom := by
    change (Fiber.fiberInclusion (p := totalProj F) (S := T'')).map
      (pullCompComponent h h' a).hom = _
    rw [pullCompComponent]
    dsimp [HasFibers.Fib.isoMk, e]
    exact hMap
  rw [hVal]
  exact IsCartesian.fac (totalProj F) (h' ≫ h)
    (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a]) cartesianLift[h' ≫ h, a]

@[reassoc]
lemma pullCompComponent_inv_fac (h : T' ⟶ T) (h' : T'' ⟶ T') (a : (totalProj F).Fiber T) :
    (pullCompComponent h h' a).inv.1 ≫ cartesianLift[h' ≫ h, a] = cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a] := by
  have := cart_comp_isStronglyCartesian h h' a
  let e := IsCartesian.domainUniqueUpToIso (totalProj F) (h' ≫ h)
    (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a]) cartesianLift[h' ≫ h, a]
  have hHom : (totalProj F).IsHomLift (𝟙 T'') e.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift (totalProj F) (h' ≫ h)
      (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a]) cartesianLift[h' ≫ h, a]
  have hInv : (totalProj F).IsHomLift (𝟙 T'') e.inv :=
    IsCartesian.domainUniqueUpToIso_hom_isHomLift (totalProj F) (h' ≫ h)
      (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a]) cartesianLift[h' ≫ h, a]
  letI := HasFibers.canonical (totalProj F)
  have hMap : (Fiber.fiberInclusion (p := totalProj F) (S := T'')).map
      (@HasFibers.Fib.homMk C (∫ᶜ F) _ _ (totalProj F)
        (HasFibers.canonical (totalProj F)) T''
        ((pull h').obj ((pull h).obj a)) ((pull (h' ≫ h)).obj a) e.inv
        hInv) = e.inv :=
    @HasFibers.Fib.map_homMk C (∫ᶜ F) _ _ (totalProj F)
      (HasFibers.canonical (totalProj F)) T''
      ((pull h').obj ((pull h).obj a)) ((pull (h' ≫ h)).obj a) e.inv
      hInv
  have hVal : (pullCompComponent h h' a).inv.1 = e.inv := by
    change (Fiber.fiberInclusion (p := totalProj F) (S := T'')).map
      (pullCompComponent h h' a).inv = _
    rw [pullCompComponent]
    dsimp [HasFibers.Fib.isoMk, e]
    exact hMap
  rw [hVal]
  exact IsCartesian.fac (totalProj F) (h' ≫ h)
    cartesianLift[h' ≫ h, a] (cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a])




/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
