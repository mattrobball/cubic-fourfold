module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.shrinkOverMap_cartLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceMapOfTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceMapOfTotal_nat_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceMapOfTotal_nat_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceMapOfTotal_pull_map
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

universe u v w w' x x'

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor


/-! ### Total-category and slice-extension base change along `r : W ⟶ T` -/




















set_option quotPrecheck false in
local notation "sCart[" F ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (F).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

section GenericSliceMap

variable {C : Type u} [Category.{v} C] {W T : C}
variable {G : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}}
variable {H : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}}











end GenericSliceMap




/-- The canonical strong transformation on slice extensions induced by precomposition
with `(Over.map r).op`, stated on the hom-shrunk pullback pseudofunctor. -/
def sliceOverMapShrink {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) :
    letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
    sliceExtension (shrinkOverMap r F hLoc) ⟶
      sliceExtension (Pseudofunctor.shrinkHoms F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}) :=
  letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  (fun (M : (shrinkOverMap r F hLoc).CoGrothendieck ⥤
        (Pseudofunctor.shrinkHoms F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}).CoGrothendieck)
      (hObj : ∀ x : (shrinkOverMap r F hLoc).CoGrothendieck,
        (totalProj (Pseudofunctor.shrinkHoms F :
          LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).obj (M.obj x) =
        (totalProj (shrinkOverMap r F hLoc)).obj x)
      (hLift : ∀ {V : C} {a b : (shrinkOverMap r F hLoc).CoGrothendieck} (φ : a ⟶ b),
        (totalProj (shrinkOverMap r F hLoc)).IsHomLift (𝟙 V) φ →
        (totalProj (Pseudofunctor.shrinkHoms F :
          LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).IsHomLift (𝟙 V) (M.map φ))
      (hPullObj : ∀ {V' V : C} (h : V' ⟶ V)
        (a : (totalProj (shrinkOverMap r F hLoc)).Fiber V),
        (fiberMapOfTotal M hObj hLift V').obj ((SliceExtension.pull h).obj a) =
          (SliceExtension.pull h).obj ((fiberMapOfTotal M hObj hLift V).obj a))
      (hCart : ∀ {V' V : C} (h : V' ⟶ V)
        (a : (totalProj (shrinkOverMap r F hLoc)).Fiber V),
        M.map sCart[shrinkOverMap r F hLoc, h, a] =
          (eqToHom (hPullObj h a)).1 ≫
            sCart[(Pseudofunctor.shrinkHoms F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}), h,
              (fiberMapOfTotal M hObj hLift V).obj a]) =>
    sliceMapOfTotal M hObj hLift hPullObj
      (fun {_ _} h {_ _} φ => sliceMapOfTotal_pull_map M hObj hLift hPullObj hCart h φ)
      (fun V a => sliceMapOfTotal_nat_id M hObj hLift hPullObj hCart V a)
      (fun {_ _ _} f g a => sliceMapOfTotal_nat_comp M hObj hLift hPullObj hCart f g a))
    (coGrothendieckOverMapShrink r F hLoc)
    (fun _ => rfl)
    (fun φ hφ => coGrothendieckShrinkOverMap_isHomLift r F hLoc φ hφ)
    (fun h a => shrinkOverMap_pull_obj r F hLoc h a)
    (fun h a => by
      have h1 := shrinkOverMap_cartLift r F hLoc h a
      dsimp only at h1
      refine Eq.trans ?_ (h1.trans ?_)
      · exact congrArg _ rfl
      · exact congrArg₂ (· ≫ ·) rfl rfl)

end HodgeAtoms.Stack
