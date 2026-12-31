module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.fiberMapOfTotal
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent.api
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
lemma sliceMapOfTotal_nat_comp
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
    {V₀ V₁ V₂ : C} (f : V₁ ⟶ V₀) (g : V₂ ⟶ V₁) (a : (totalProj G).Fiber V₀) :
    (fiberMapOfTotal M hObj hLift V₂).map (SliceExtension.pullCompComponent f g a).hom ≫
        eqToHom (hPullObj g ((SliceExtension.pull f).obj a)) ≫
        (SliceExtension.pull g).map (eqToHom (hPullObj f a)) =
      eqToHom (hPullObj (g ≫ f) a) ≫
        (SliceExtension.pullCompComponent f g ((fiberMapOfTotal M hObj hLift V₀).obj a)).hom := by
  let a' := (fiberMapOfTotal M hObj hLift V₀).obj a
  have := SliceExtension.cart_comp_isStronglyCartesian f g a'
  apply SliceExtension.ext_of_cart (g ≫ f)
    (sCart[H, g, (SliceExtension.pull f).obj a'] ≫ sCart[H, f, a'])
  rw [SliceExtension.comp_val, SliceExtension.comp_val, SliceExtension.comp_val,
    Category.assoc, Category.assoc, Category.assoc,
    SliceExtension.pullCompComponent_hom_fac f g a', ← hCart (g ≫ f) a]
  change M.map (SliceExtension.pullCompComponent f g a).hom.1 ≫ _ = _
  have hfac := SliceExtension.pullCompComponent_hom_fac f g a
  have hmap := congrArg M.map hfac
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hmap
  rw [← hmap]
  have hpull := SliceExtension.pullMap_fac g (eqToHom (hPullObj f a))
  rw [← Category.assoc _ sCart[H, g, (SliceExtension.pull f).obj a'], hpull, Category.assoc,
    ← hCart f a,
    ← Category.assoc (eqToHom (hPullObj g ((SliceExtension.pull f).obj a))).1,
    ← hCart g ((SliceExtension.pull f).obj a)]








end GenericSliceMap





end HodgeAtoms.Stack
