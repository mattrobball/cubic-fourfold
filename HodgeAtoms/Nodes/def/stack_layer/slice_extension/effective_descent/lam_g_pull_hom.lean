module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lamG_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.mcHomE
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.mcInv_fac

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Comparison

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension

variable {Y : Over S} {X₁ X₂ : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S}

set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : F.obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

/-- In the slice extension, `pullHom` factors through the chosen Cartesian lifts. -/
lemma sliceExtension_pullHom_fac {X₁' X₂' T T' : C}
    {M₁ : (sliceExtension F).obj ⟨op X₁'⟩} {M₂ : (sliceExtension F).obj ⟨op X₂'⟩}
    {p₁ : T ⟶ X₁'} {p₂ : T ⟶ X₂'}
    (φ : ((sliceExtension F).map p₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((sliceExtension F).map p₂.op.toLoc).toFunctor.obj M₂)
    (s : T' ⟶ T) (sp₁ : T' ⟶ X₁') (sp₂ : T' ⟶ X₂')
    (hs₁ : s ≫ p₁ = sp₁) (hs₂ : s ≫ p₂ = sp₂) :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension F)
      φ s sp₁ sp₂ hs₁ hs₂).1 ≫ cartesianLift[sp₂, M₂] =
    (mcHomE p₁ s sp₁ hs₁ M₁).1 ≫
      cartesianLift[s, (pull p₁).obj M₁] ≫
      (φ : (pull p₁).obj M₁ ⟶ (pull p₂).obj M₂).1 ≫ cartesianLift[p₂, M₂] := by
  subst hs₁ hs₂
  have hval : (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension F)
        φ s (s ≫ p₁) (s ≫ p₂) rfl rfl).1 =
      (mcHomE p₁ s (s ≫ p₁) rfl M₁).1 ≫ ((pull s).map φ).1 ≫
        (((sliceExtension F).mapComp' p₂.op.toLoc s.op.toLoc (s ≫ p₂).op.toLoc
          rfl).inv.toNatTrans.app M₂).1 := rfl
  refine (eq_whisker hval _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine whisker_eq _ ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ (mcInv_fac (F := F) p₂ s (s ≫ p₂) rfl M₂)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((eq_whisker (pullMap_fac s (φ : (pull p₁).obj M₁ ⟶ (pull p₂).obj M₂)) _).trans
      (Category.assoc _ _ _))

/-- `lam` turns the restriction maps of `F` into those of the slice extension. -/
lemma lamG_pullHom {Y'' : Over S} (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂)
    {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    (v : (F.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj x₂)
    (g : Y'' ⟶ Y) (gf₁ : Y'' ⟶ Over.mk w₁) (gf₂ : Y'' ⟶ Over.mk w₂) (h₁ : g ≫ f₁ = gf₁)
    (h₂ : g ≫ f₂ = gf₂) :
    lam gf₁ gf₂ (pullHom v g gf₁ gf₂ h₁ h₂) =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension F)
        (lam f₁ f₂ v) g.left gf₁.left gf₂.left (by rw [← h₁]; rfl) (by rw [← h₂]; rfl) := by
  have h₁' : g.left ≫ f₁.left = gf₁.left := by rw [← h₁]; rfl
  refine @ext_of_cart _ _ _ _ _ _ _ _ _ _ _
    (cart_isStronglyCartesian (F := F) gf₂.left (SliceExtension.mk w₂ x₂)) _ _ ?_
  refine Eq.trans ?_ (sliceExtension_pullHom_fac (F := F) (X₁' := X₁) (X₂' := X₂)
    (M₁ := SliceExtension.mk w₁ x₁) (M₂ := SliceExtension.mk w₂ x₂)
    (p₁ := f₁.left) (p₂ := f₂.left)
    (lam f₁ f₂ v) g.left gf₁.left gf₂.left h₁' (by rw [← h₂]; rfl)).symm
  refine (lamG_fac gf₁ gf₂ _).trans ?_
  refine (whisker_eq _ (mk_pullHom (G := F) v g gf₁ gf₂ h₁ h₂)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (eq_whisker (isoP_inv_cgHom (F := F) f₁ x₁ g gf₁ h₁) _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ (lamG_fac f₁ f₂ v).symm).trans ?_
  refine (eq_whisker (mcHom_cart (F := F) (SliceExtension.mk w₁ x₁) f₁.left g.left gf₁.left
    h₁').symm _).trans ?_
  exact Category.assoc _ _ _

end Comparison

end HodgeAtoms.Stack
