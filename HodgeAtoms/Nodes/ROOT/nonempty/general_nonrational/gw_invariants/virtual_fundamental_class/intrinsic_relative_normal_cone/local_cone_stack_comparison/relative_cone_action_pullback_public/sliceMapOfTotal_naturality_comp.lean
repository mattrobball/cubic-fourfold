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









lemma sliceMapOfTotal_naturality_comp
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
    (hNatComp : ∀ {V₀ V₁ V₂ : C} (f : V₁ ⟶ V₀) (g : V₂ ⟶ V₁)
      (a : (totalProj G).Fiber V₀),
      (fiberMapOfTotal M hObj hLift V₂).map (SliceExtension.pullCompComponent f g a).hom ≫
          eqToHom (hPullObj g ((SliceExtension.pull f).obj a)) ≫
          (SliceExtension.pull g).map (eqToHom (hPullObj f a)) =
        eqToHom (hPullObj (g ≫ f) a) ≫
          (SliceExtension.pullCompComponent f g ((fiberMapOfTotal M hObj hLift V₀).obj a)).hom)
    {V₀ V₁ V₂ : LocallyDiscrete Cᵒᵖ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂) :
    (sliceMapOfTotal_nat M hObj hLift hPullObj hPullMap (f ≫ g)).hom ≫
        (fiberMapOfTotal M hObj hLift V₀.as.unop).toCatHom ◁ ((sliceExtension H).mapComp f g).hom =
      ((sliceExtension G).mapComp f g).hom ▷ (fiberMapOfTotal M hObj hLift V₂.as.unop).toCatHom ≫
        (Bicategory.associator ((sliceExtension G).map f) ((sliceExtension G).map g)
          (fiberMapOfTotal M hObj hLift V₂.as.unop).toCatHom).hom ≫
        (sliceExtension G).map f ◁
          (sliceMapOfTotal_nat M hObj hLift hPullObj hPullMap g).hom ≫
        (Bicategory.associator ((sliceExtension G).map f)
          (fiberMapOfTotal M hObj hLift V₁.as.unop).toCatHom
          ((sliceExtension H).map g)).inv ≫
        (sliceMapOfTotal_nat M hObj hLift hPullObj hPullMap f).hom ▷
          (sliceExtension H).map g ≫
        (Bicategory.associator (fiberMapOfTotal M hObj hLift V₀.as.unop).toCatHom
          ((sliceExtension H).map f) ((sliceExtension H).map g)).hom := by
  apply Cat.Hom₂.ext
  ext a
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
  have h0 : (sliceMapOfTotal_nat M hObj hLift hPullObj hPullMap (f ≫ g)).hom.toNatTrans.app a =
      eqToHom (hPullObj (g.as.unop ≫ f.as.unop) a) := rfl
  have h1_inner : ((sliceExtension H).mapComp f g).hom.toNatTrans.app
        ((fiberMapOfTotal M hObj hLift V₀.as.unop).obj a) =
      (SliceExtension.pullCompComponent f.as.unop g.as.unop
        ((fiberMapOfTotal M hObj hLift V₀.as.unop).obj a)).hom := by
    simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app]
    rfl
  have h1 : ((fiberMapOfTotal M hObj hLift V₀.as.unop).toCatHom ◁
      ((sliceExtension H).mapComp f g).hom).toNatTrans.app a =
      (SliceExtension.pullCompComponent f.as.unop g.as.unop
        ((fiberMapOfTotal M hObj hLift V₀.as.unop).obj a)).hom := h1_inner
  have h2_inner : ((sliceExtension G).mapComp f g).hom.toNatTrans.app a =
      (SliceExtension.pullCompComponent f.as.unop g.as.unop a).hom := by
    simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans]
    exact SliceExtension.pullComp_hom_app f.as.unop g.as.unop a
  have h2 : (((sliceExtension G).mapComp f g).hom ▷
      (fiberMapOfTotal M hObj hLift V₂.as.unop).toCatHom).toNatTrans.app a =
      (fiberMapOfTotal M hObj hLift V₂.as.unop).map
        (SliceExtension.pullCompComponent f.as.unop g.as.unop a).hom :=
    congrArg (fiberMapOfTotal M hObj hLift V₂.as.unop).map h2_inner
  have h3 : ((sliceExtension G).map f ◁
      (sliceMapOfTotal_nat M hObj hLift hPullObj hPullMap g).hom).toNatTrans.app a =
      eqToHom (hPullObj g.as.unop ((SliceExtension.pull f.as.unop).obj a)) := rfl
  have h4 : ((sliceMapOfTotal_nat M hObj hLift hPullObj hPullMap f).hom ▷
      (sliceExtension H).map g).toNatTrans.app a =
      (SliceExtension.pull g.as.unop).map (eqToHom (hPullObj f.as.unop a)) := rfl
  have h5 : (Bicategory.associator ((sliceExtension G).map f) ((sliceExtension G).map g)
      (fiberMapOfTotal M hObj hLift V₂.as.unop).toCatHom).hom.toNatTrans.app a =
      𝟙 ((fiberMapOfTotal M hObj hLift V₂.as.unop).obj
        ((SliceExtension.pull g.as.unop).obj ((SliceExtension.pull f.as.unop).obj a))) := rfl
  have h6 : (Bicategory.associator ((sliceExtension G).map f)
      (fiberMapOfTotal M hObj hLift V₁.as.unop).toCatHom
      ((sliceExtension H).map g)).inv.toNatTrans.app a =
      𝟙 ((SliceExtension.pull g.as.unop).obj
        ((fiberMapOfTotal M hObj hLift V₁.as.unop).obj ((SliceExtension.pull f.as.unop).obj a))) := rfl
  have h7 : (Bicategory.associator (fiberMapOfTotal M hObj hLift V₀.as.unop).toCatHom
      ((sliceExtension H).map f) ((sliceExtension H).map g)).hom.toNatTrans.app a =
      𝟙 ((SliceExtension.pull g.as.unop).obj
        ((SliceExtension.pull f.as.unop).obj ((fiberMapOfTotal M hObj hLift V₀.as.unop).obj a))) := rfl
  have hL := congrArg₂ (· ≫ ·) h0 h1
  have hR47 := (congrArg₂ (· ≫ ·) h4 h7).trans (Category.comp_id _)
  have hR6 := (congrArg₂ (· ≫ ·) h6 hR47).trans (Category.id_comp _)
  have hR5 := (congrArg₂ (· ≫ ·) h5 (congrArg₂ (· ≫ ·) h3 hR6)).trans (Category.id_comp _)
  have hR := congrArg₂ (· ≫ ·) h2 hR5
  exact hL.trans ((hNatComp f.as.unop g.as.unop a).symm.trans hR.symm)


end GenericSliceMap





end HodgeAtoms.Stack
