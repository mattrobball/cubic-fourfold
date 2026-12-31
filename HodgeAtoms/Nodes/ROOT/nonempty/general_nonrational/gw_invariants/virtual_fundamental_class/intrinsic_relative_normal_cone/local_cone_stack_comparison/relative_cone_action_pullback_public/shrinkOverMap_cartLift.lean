module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.shrinkOverMap_pull_obj
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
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



set_option backward.isDefEq.respectTransparency false in
lemma shrinkOverMap_cartLift {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) {V' V : C} (h : V' ⟶ V)
    (c : (totalProj (shrinkOverMap r F hLoc)).Fiber V) :
    letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
    let M : (shrinkOverMap r F hLoc).CoGrothendieck ⥤
        (Pseudofunctor.shrinkHoms F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}).CoGrothendieck :=
      coGrothendieckOverMapShrink r F hLoc
    M.map sCart[shrinkOverMap r F hLoc, h, c] =
      (eqToHom (shrinkOverMap_pull_obj r F hLoc h c)).1 ≫
        sCart[(Pseudofunctor.shrinkHoms F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}), h,
          (fiberMapOfTotal M (fun _ => rfl)
            (fun φ hφ => coGrothendieckShrinkOverMap_isHomLift r F hLoc φ hφ) V).obj c] := by
  let _ : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  let _ : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
  rcases c with ⟨⟨⟨C₀, rC, fC⟩, xC⟩, hC⟩
  change C₀ = V at hC
  subst hC
  rcases rC with ⟨⟨⟩⟩
  rw [SliceExtension.eqToHom_val]
  let F' : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'} := Pseudofunctor.shrinkHoms F
  let baseMap (k : V' ⟶ T) (hk : h ≫ (fC ≫ r) = k) :
      Over.mk k ⟶ Over.mk (fC ≫ r) := Over.homMk h hk
  let domain (k : V' ⟶ T) (hk : h ≫ (fC ≫ r) = k) : F'.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift (F := F') xC (baseMap k hk)
  have transport (k : V' ⟶ T) (hk : h ≫ (fC ≫ r) = k)
      (e : domain k hk = domain (h ≫ (fC ≫ r)) rfl) :
      Pseudofunctor.CoGrothendieck.cartesianLift (F := F') xC (baseMap k hk) =
        eqToHom e ≫ Pseudofunctor.CoGrothendieck.cartesianLift (F := F') xC
          (baseMap (h ≫ (fC ≫ r)) rfl) := by
    subst k
    rw [eqToHom_refl, Category.id_comp]
  exact transport ((h ≫ fC) ≫ r) (Category.assoc h fC r).symm _


end HodgeAtoms.Stack
