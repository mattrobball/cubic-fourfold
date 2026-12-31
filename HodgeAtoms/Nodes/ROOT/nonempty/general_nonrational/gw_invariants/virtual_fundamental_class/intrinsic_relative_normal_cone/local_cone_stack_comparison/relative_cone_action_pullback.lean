module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.overMapLocallySmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceMapOfTotal_nat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Monoidal.Category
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

set_option quotPrecheck false in
local notation "Quotient" T:arg => LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}

/-! ### Total-category and slice-extension base change along `r : W ⟶ T` -/


private lemma overMap_mapId_inv_map₂ {T W : Scheme.{0}} (r : W ⟶ T) (F : Quotient T)
    (X : Over W) :
    F.map₂ ((OverMap r).mapId ⟨op X⟩).inv =
      𝟙 (F.map (𝟙 ((OverMap r).obj ⟨op X⟩))) := by
  have h1 : ((OverMap r).mapId ⟨op X⟩).inv = 𝟙 _ := Subsingleton.elim _ _
  rw [h1]
  exact F.map₂_id _

private lemma overMap_mapComp_inv_map₂ {T W : Scheme.{0}} (r : W ⟶ T) (F : Quotient T)
    {X Y Z : Over W} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map₂ ((OverMap r).mapComp g.op.toLoc f.op.toLoc).inv =
      𝟙 (F.map ((OverMap r).map g.op.toLoc ≫ (OverMap r).map f.op.toLoc)) := by
  have h1 : ((OverMap r).mapComp g.op.toLoc f.op.toLoc).inv = 𝟙 _ := Subsingleton.elim _ _
  rw [h1]
  exact F.map₂_id _



lemma coGrothendieckOverMapShrink_isHomLift {C : Type u} [Category.{v} C] {T W : C} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hLoc : ∀ U, LocallySmall.{x} (F.obj U))
    {V' V : C} (h : V' ⟶ V)
    {a b : letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
      (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}).CoGrothendieck}
    (φ : a ⟶ b)
    (hφ : letI : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
      (totalProj (Pseudofunctor.shrinkHoms ((OverMap r).comp F) :
        LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'})).IsHomLift h φ) :
    letI : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
    (totalProj (Pseudofunctor.shrinkHoms F :
      LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'})).IsHomLift h
      ((coGrothendieckOverMapShrink r F hLoc).map φ) := by
  let _ : ∀ U, LocallySmall.{x} (F.obj U) := hLoc
  let _ : ∀ U, LocallySmall.{x} (((OverMap r).comp F).obj U) := overMapLocallySmall r F hLoc
  cases hφ
  exact Functor.IsHomLift.map ((coGrothendieckOverMapShrink r F hLoc).map φ)















section GenericSliceMap

variable {C : Type u} [Category.{v} C] {W T : C}
variable {G : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{x, w'}}
variable {H : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, w'}}




private lemma sliceExtension_mapComp_hom_app
    {V₀ V₁ V₂ : LocallyDiscrete Cᵒᵖ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)
    (a : (totalProj G).Fiber V₀.as.unop) :
    ((sliceExtension G).mapComp f g).hom.toNatTrans.app a =
      (SliceExtension.pullCompComponent f.as.unop g.as.unop a).hom := by
  simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app]
  rfl


private lemma sliceMapOfTotal_nat_hom_app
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
    {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V') (a : (totalProj G).Fiber V.as.unop) :
    (sliceMapOfTotal_nat M hObj hLift hPullObj hPullMap f).hom.toNatTrans.app a =
      eqToHom (hPullObj f.as.unop a) := rfl




end GenericSliceMap





end HodgeAtoms.Stack
