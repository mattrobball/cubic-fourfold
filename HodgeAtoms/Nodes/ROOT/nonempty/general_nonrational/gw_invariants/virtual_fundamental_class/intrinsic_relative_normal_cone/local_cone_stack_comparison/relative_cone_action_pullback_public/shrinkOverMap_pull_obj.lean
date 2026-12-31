module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.coGrothendieckShrinkOverMap_isHomLift
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull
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





















section GenericSliceMap

variable {C : Type u} [Category.{v} C] {W T : C}
variable {G : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}}
variable {H : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}}











end GenericSliceMap


lemma shrinkOverMap_pull_obj {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U)) {V' V : C} (h : V' ⟶ V)
    (a : (totalProj (shrinkOverMap r F hLoc)).Fiber V) :
    letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
    let M : (shrinkOverMap r F hLoc).CoGrothendieck ⥤
        (Pseudofunctor.shrinkHoms F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}).CoGrothendieck :=
      coGrothendieckOverMapShrink r F hLoc
    (fiberMapOfTotal M (fun _ => rfl)
        (fun φ hφ => coGrothendieckShrinkOverMap_isHomLift r F hLoc φ hφ) V').obj
        ((SliceExtension.pull h).obj a) =
      (SliceExtension.pull h).obj
        ((fiberMapOfTotal M (fun _ => rfl)
          (fun φ hφ => coGrothendieckShrinkOverMap_isHomLift r F hLoc φ hφ) V).obj a) := by
  let _ : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  let _ : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
  rcases a with ⟨⟨⟨A₀, rA, fA⟩, xA⟩, hA⟩
  change A₀ = V at hA
  subst hA
  rcases rA with ⟨⟨⟩⟩
  apply Subtype.ext
  let F' : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'} := Pseudofunctor.shrinkHoms F
  let domain (k : V' ⟶ T) (hk : h ≫ (fA ≫ r) = k) : F'.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift (F := F') xA
      (Over.homMk h hk : Over.mk k ⟶ Over.mk (fA ≫ r))
  have domain_eq (k : V' ⟶ T) (hk : h ≫ (fA ≫ r) = k) :
      domain k hk = domain (h ≫ (fA ≫ r)) rfl := by
    subst k
    rfl
  exact domain_eq ((h ≫ fA) ≫ r) (Category.assoc h fA r).symm



end HodgeAtoms.Stack
