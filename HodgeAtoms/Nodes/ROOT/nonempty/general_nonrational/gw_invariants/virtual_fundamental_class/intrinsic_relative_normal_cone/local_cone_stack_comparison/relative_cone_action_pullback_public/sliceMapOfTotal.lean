module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceMapOfTotal_naturality_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceMapOfTotal_naturality_id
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










/-- Assemble a strong transformation `sliceExtension G ⟶ sliceExtension H` from the
induced strict-fibre functors. The pullback comparison at `a` is `eqToIso (hPullObj h a)`,
with naturality from `hPullMap` and coherence from `hNatId` and `hNatComp`. -/
def sliceMapOfTotal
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
    (hNatComp : ∀ {V₀ V₁ V₂ : C} (f : V₁ ⟶ V₀) (g : V₂ ⟶ V₁)
      (a : (totalProj G).Fiber V₀),
      (fiberMapOfTotal M hObj hLift V₂).map (SliceExtension.pullCompComponent f g a).hom ≫
          eqToHom (hPullObj g ((SliceExtension.pull f).obj a)) ≫
          (SliceExtension.pull g).map (eqToHom (hPullObj f a)) =
        eqToHom (hPullObj (g ≫ f) a) ≫
          (SliceExtension.pullCompComponent f g ((fiberMapOfTotal M hObj hLift V₀).obj a)).hom) :
    sliceExtension G ⟶ sliceExtension H where
  app V := (fiberMapOfTotal M hObj hLift V.as.unop).toCatHom
  naturality f :=
    sliceMapOfTotal_nat M hObj hLift (hPullObj := hPullObj) (hPullMap := hPullMap) f
  naturality_naturality {V V'} f g η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext a
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.Hom₂.id_app, Cat.Hom₂.id_app, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  naturality_id V := sliceMapOfTotal_naturality_id M hObj hLift hPullObj hPullMap hNatId V
  naturality_comp f g := sliceMapOfTotal_naturality_comp M hObj hLift hPullObj hPullMap hNatComp f g

end GenericSliceMap





end HodgeAtoms.Stack
