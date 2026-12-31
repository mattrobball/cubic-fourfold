module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.fiberMapOfTotal
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
public import Mathlib.CategoryTheory.Category.Quiv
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

set_option backward.isDefEq.respectTransparency false in
lemma sliceMapOfTotal_pull_map
    (M : G.CoGrothendieck ⥤ H.CoGrothendieck)
    (hObj : ∀ x : G.CoGrothendieck, (totalProj H).obj (M.obj x) = (totalProj G).obj x)
    (hLift : ∀ {V : C} {a b : G.CoGrothendieck} (φ : a ⟶ b),
      (totalProj G).IsHomLift (𝟙 V) φ → (totalProj H).IsHomLift (𝟙 V) (M.map φ))
    (hPullObj : ∀ {V' V : C} (h : V' ⟶ V) (a : (totalProj G).Fiber V),
      (fiberMapOfTotal M hObj hLift V').obj ((SliceExtension.pull h).obj a) =
        (SliceExtension.pull h).obj ((fiberMapOfTotal M hObj hLift V).obj a))
    (hCart : ∀ {V' V : C} (h : V' ⟶ V) (a : (totalProj G).Fiber V),
      M.map sCart[G, h, a] =
        (eqToHom (hPullObj h a)).1 ≫ sCart[H, h, (fiberMapOfTotal M hObj hLift V).obj a])
    {V' V : C} (h : V' ⟶ V)
    {a b : (totalProj G).Fiber V} (φ : a ⟶ b) :
    (fiberMapOfTotal M hObj hLift V').map ((SliceExtension.pull h).map φ) ≫
        eqToHom (hPullObj h b) =
      eqToHom (hPullObj h a) ≫
        (SliceExtension.pull h).map ((fiberMapOfTotal M hObj hLift V).map φ) := by
  let b' := (fiberMapOfTotal M hObj hLift V).obj b
  apply SliceExtension.ext_of_cart h sCart[H, h, b']
  rw [SliceExtension.comp_val, SliceExtension.comp_val, Category.assoc, Category.assoc]
  change M.map ((SliceExtension.pull h).map φ).1 ≫
      (eqToHom (hPullObj h b)).1 ≫ sCart[H, h, b'] = _
  rw [← hCart h b, ← CategoryTheory.Functor.map_comp, SliceExtension.pullMap_fac h φ,
    CategoryTheory.Functor.map_comp, hCart h a, Category.assoc]
  exact congrArg ((eqToHom (hPullObj h a)).1 ≫ ·)
    (SliceExtension.pullMap_fac h ((fiberMapOfTotal M hObj hLift V).map φ)).symm










end GenericSliceMap





end HodgeAtoms.Stack
