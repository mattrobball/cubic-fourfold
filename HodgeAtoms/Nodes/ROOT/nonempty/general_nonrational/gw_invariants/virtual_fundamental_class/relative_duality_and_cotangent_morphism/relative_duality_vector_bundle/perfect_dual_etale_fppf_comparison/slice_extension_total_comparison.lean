module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp_inv_fac

@[expose] public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Functor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

universe v u w w'

variable {C : Type u} [Category.{v} C] {S : C}

-- Transport the library lift's codomain from the strict-fibre representative.
set_option quotPrecheck false in
local notation "cartesianLift[" P ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (P).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison from the total category of the slice extension to the original total
category. On a morphism, compose its fibre map with the chosen Cartesian arrow. -/
@[blueprint "slice_extension_total_comparison"]
def sliceExtensionTotalComparison
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) :
    CoGrothendieck (sliceExtension F) ⥤ CoGrothendieck F where
  obj A := A.fiber.1
  map {A B} f := f.fiber.1 ≫ cartesianLift[F, f.base, B.fiber]
  map_id A := by
    change (SliceExtension.pullIdApp A.fiber).inv.1 ≫
      cartesianLift[F, 𝟙 A.base, A.fiber] = 𝟙 A.fiber.1
    exact SliceExtension.pullIdApp_inv_fac A.fiber
  map_comp {A B D} f g := by
    let g' : B.fiber ⟶ (SliceExtension.pull g.base).obj D.fiber := g.fiber
    change (f.fiber.1 ≫ ((SliceExtension.pull f.base).map
      (X := B.fiber) (Y := (SliceExtension.pull g.base).obj D.fiber) g').1 ≫
      ((SliceExtension.pullComp g.base f.base).inv.app D.fiber).1) ≫
      cartesianLift[F, f.base ≫ g.base, D.fiber] =
      (f.fiber.1 ≫ cartesianLift[F, f.base, B.fiber]) ≫
        g'.1 ≫ cartesianLift[F, g.base, D.fiber]
    rw [SliceExtension.pullComp_inv_app g.base f.base D.fiber]
    simp only [Category.assoc, SliceExtension.pullCompComponent_inv_fac]
    have h := SliceExtension.pullMap_fac f.base (a := B.fiber)
      (b := (SliceExtension.pull g.base).obj D.fiber) g'
    simpa only [Category.assoc] using
      congrArg (fun m => f.fiber.1 ≫ m ≫ cartesianLift[F, g.base, D.fiber]) h

end HodgeAtoms.Stack
