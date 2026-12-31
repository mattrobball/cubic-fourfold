module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_functor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cg_hom_map_comp_hom_comp_cartesian_lift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_cartesian_lift
import Mathlib.Tactic.TypeStar
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_inv_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lamG_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.mcHom_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.mcInv_fac

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Comparison

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension

-- Transport the library lift's codomain from the strict-fibre representative.
set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : F.obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

section Lam

variable {T : C} {g : T ⟶ S} {ι : Type*} {X : ι → C} {w : ∀ i, X i ⟶ S}
  (φ : ∀ i, Over.mk (w i) ⟶ Over.mk g)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- `lamFunctor` sends the descent datum of `x` over `(T, g)` to the descent datum of `(g, x)`. -/
def lamToDescentDataIso (x : F.obj ⟨op (Over.mk g)⟩) :
    (lamFunctor φ).obj ((F.toDescentData φ).obj x) ≅
      ((sliceExtension F).toDescentData (fun i => (φ i).left)).obj (SliceExtension.mk g x) :=
  Pseudofunctor.DescentData.isoMk (fun i => isoP (φ i) x) (by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    let comparison : (pull f₁).obj ((pull (φ i₁).left).obj (SliceExtension.mk g x)) ⟶
        (pull q).obj (SliceExtension.mk g x) :=
      ((sliceExtension F).mapComp' (φ i₁).left.op.toLoc f₁.op.toLoc q.op.toLoc
        (by subst hf₁; rfl)).inv.toNatTrans.app (SliceExtension.mk g x)
    have comparisonFac : comparison.1 ≫ cartesianLift[q, SliceExtension.mk g x] =
        cartesianLift[f₁, (pull (φ i₁).left).obj (SliceExtension.mk g x)] ≫
          cartesianLift[(φ i₁).left, SliceExtension.mk g x] :=
      mcInv_fac (φ i₁).left f₁ q hf₁ (SliceExtension.mk g x)
    change (pull f₁).map (isoP (φ i₁) x).hom ≫
        (comparison ≫ mcHomE (φ i₂).left f₂ q hf₂ (SliceExtension.mk g x)) =
      lamHom φ ((F.toDescentData φ).obj x) q f₁ f₂ hf₁ hf₂ ≫ (pull f₂).map (isoP (φ i₂) x).hom
    have := cart_isStronglyCartesian (F := F) f₂ ((pull (φ i₂).left).obj (SliceExtension.mk g x))
    have := cart_isStronglyCartesian (F := F) (φ i₂).left (SliceExtension.mk g x)
    refine ext_of_cart (f₂ ≫ (φ i₂).left)
      (cartesianLift[f₂, (pull (φ i₂).left).obj (SliceExtension.mk g x)] ≫
          cartesianLift[(φ i₂).left, SliceExtension.mk g x]) ?_
    rw [comp_val, comp_val, Category.assoc, Category.assoc, mcHom_fac, comparisonFac,
      pullMap_fac_assoc, isoP_hom_fac]
    rw [comp_val]
    let f₁' := Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₁)) f₁ (fac_w φ hf₁)
    let f₂' := Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₂)) f₂ (fac_w φ hf₂)
    let q' := Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk g) q rfl
    have h₁ : f₁' ≫ φ i₁ = q' := Over.OverMorphism.ext hf₁
    have h₂ : f₂' ≫ φ i₂ = q' := Over.OverMorphism.ext hf₂
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (whisker_eq _ (pullMap_fac_assoc f₂ (isoP (φ i₂) x).hom _).symm)
    refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (isoP_hom_fac (φ i₂) x).symm))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (eq_whisker (lamG_fac f₁' f₂' _).symm _)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (whisker_eq _ (cgHom_mapComp'_hom_comp_cartesianLift (G := F) f₂' (φ i₂) q' h₂
      ((F.mapComp' (φ i₁).op.toLoc f₁'.op.toLoc q'.op.toLoc
        (by rw [← h₁]; rfl)).inv.toNatTrans.app x)).symm)
    refine Eq.trans ?_ (whisker_eq _ (cartesianLift_comp_cartesianLift (G := F) f₁' (φ i₁) q' h₁))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact eq_whisker (isoP_inv_fac f₁' ((F.map (φ i₁).op.toLoc).toFunctor.obj x)).symm _)

end Lam

end Comparison

end HodgeAtoms.Stack
