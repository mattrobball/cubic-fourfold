module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceMapOfTotal_nat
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








lemma sliceMapOfTotal_naturality_id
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
    (hNatId : ∀ (V : C) (a : (totalProj G).Fiber V),
      (fiberMapOfTotal M hObj hLift V).map (SliceExtension.pullIdApp a).hom =
        eqToHom (hPullObj (𝟙 V) a) ≫
          (SliceExtension.pullIdApp ((fiberMapOfTotal M hObj hLift V).obj a)).hom)
    (V : LocallyDiscrete Cᵒᵖ) :
    (sliceMapOfTotal_nat M hObj hLift hPullObj hPullMap (𝟙 V)).hom ≫
        (fiberMapOfTotal M hObj hLift V.as.unop).toCatHom ◁ ((sliceExtension H).mapId V).hom =
      ((sliceExtension G).mapId V).hom ▷ (fiberMapOfTotal M hObj hLift V.as.unop).toCatHom ≫
        (Bicategory.leftUnitor (fiberMapOfTotal M hObj hLift V.as.unop).toCatHom).hom ≫
        (Bicategory.rightUnitor (fiberMapOfTotal M hObj hLift V.as.unop).toCatHom).inv := by
  apply Cat.Hom₂.ext
  ext a
  change eqToHom (hPullObj (𝟙 V.as.unop) a) ≫
      (SliceExtension.pullIdApp ((fiberMapOfTotal M hObj hLift V.as.unop).obj a)).hom =
    (fiberMapOfTotal M hObj hLift V.as.unop).map (SliceExtension.pullIdApp a).hom ≫
      𝟙 _ ≫ 𝟙 _
  simp only [Category.comp_id]
  exact (hNatId V.as.unop a).symm



end GenericSliceMap





end HodgeAtoms.Stack
