module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.fiberMapOfTotal
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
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





















section GenericSliceMap

variable {C : Type u} [Category.{v} C] {W T : C}
variable {G : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}}
variable {H : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}}






/-- The pullback comparison has component `eqToIso (hPullObj f.as.unop a)` at `a`.
Its naturality is the morphism compatibility `hPullMap`. -/
def sliceMapOfTotal_nat
    (M : G.CoGrothendieck ⥤ H.CoGrothendieck)
    (hObj : ∀ x : G.CoGrothendieck, (totalProj H).obj (M.obj x) = (totalProj G).obj x)
    (hLift : ∀ {V : C} {a b : G.CoGrothendieck} (φ : a ⟶ b),
      (totalProj G).IsHomLift (𝟙 V) φ → (totalProj H).IsHomLift (𝟙 V) (M.map φ))
    (hPullObj : ∀ {V' V : C} (h : V' ⟶ V) (a : (totalProj G).Fiber V),
      (fiberMapOfTotal M hObj hLift V').obj ((SliceExtension.pull h).obj a) =
        (SliceExtension.pull h).obj ((fiberMapOfTotal M hObj hLift V).obj a))
    (hPullMap : ∀ {V' V : C} (h : V' ⟶ V)
      {a b : (totalProj G).Fiber V} (φ : a ⟶ b),
      (fiberMapOfTotal M hObj hLift V').map ((SliceExtension.pull h).map φ) ≫
          eqToHom (hPullObj h b) =
        eqToHom (hPullObj h a) ≫
          (SliceExtension.pull h).map ((fiberMapOfTotal M hObj hLift V).map φ))
    {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V') :
    (sliceExtension G).map f ≫ (fiberMapOfTotal M hObj hLift V'.as.unop).toCatHom ≅
      (fiberMapOfTotal M hObj hLift V.as.unop).toCatHom ≫ (sliceExtension H).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (app := fun a => eqToIso (hPullObj f.as.unop a))
    (naturality := fun φ => hPullMap f.as.unop φ))





end GenericSliceMap





end HodgeAtoms.Stack
