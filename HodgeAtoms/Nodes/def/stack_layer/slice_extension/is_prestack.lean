module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
import Mathlib.Tactic.Lemma
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_inv_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lamG_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.mcHomE
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.mcHom_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.mcInv_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

set_option linter.style.haveILetI false

noncomputable section

set_option maxHeartbeats 2000000

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

/-! ### Morphisms of the Grothendieck construction with a given base -/

section CoGroth

variable {B : Type u₂} [Category.{v₂} B] {G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v₃, u₃}}


/-- The restriction of a morphism `u : f₁^* x₁ ⟶ f₂^* x₂` along `s`, read in `∫ᶜ G`. -/
lemma mk_pullHom {X₁ X₂ Y Y' : B} {x₁ : G.obj ⟨op X₁⟩} {x₂ : G.obj ⟨op X₂⟩}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (u : (G.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (G.map f₂.op.toLoc).toFunctor.obj x₂)
    (s : Y' ⟶ Y) (sf₁ : Y' ⟶ X₁) (sf₂ : Y' ⟶ X₂) (h₁ : s ≫ f₁ = sf₁) (h₂ : s ≫ f₂ = sf₂) :
    (Pseudofunctor.CoGrothendieck.Hom.mk sf₂ (pullHom u s sf₁ sf₂ h₁ h₂) :
      (⟨Y', (G.map sf₁.op.toLoc).toFunctor.obj x₁⟩ : ∫ᶜ G) ⟶ ⟨X₂, x₂⟩) =
      @CategoryStruct.comp (∫ᶜ G) _
        ⟨Y', (G.map sf₁.op.toLoc).toFunctor.obj x₁⟩
        ⟨Y, (G.map f₁.op.toLoc).toFunctor.obj x₁⟩ ⟨X₂, x₂⟩
        (Pseudofunctor.CoGrothendieck.Hom.mk s
          ((G.mapComp' f₁.op.toLoc s.op.toLoc sf₁.op.toLoc
            (by subst h₁; rfl)).hom.toNatTrans.app x₁))
        (Pseudofunctor.CoGrothendieck.Hom.mk f₂ u) := by
  subst h₁ h₂
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · simp [pullHom, Pseudofunctor.mapComp'_eq_mapComp]

@[simp]
lemma pullHom_id' {X₁ Y Y' : B} {x₁ : G.obj ⟨op X₁⟩} {f₁ : Y ⟶ X₁} (s : Y' ⟶ Y)
    (sf₁ : Y' ⟶ X₁) (h₁ : s ≫ f₁ = sf₁) :
    pullHom (𝟙 ((G.map f₁.op.toLoc).toFunctor.obj x₁)) s sf₁ sf₁ h₁ h₁ = 𝟙 _ := by
  simp [pullHom]

end CoGroth

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Dictionary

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

@[simp] lemma sliceExtension_map_obj {T T' : C} (f : T' ⟶ T) (M : ((totalProj F).Fiber T)) :
    ((sliceExtension F).map f.op.toLoc).toFunctor.obj M = (pull f).obj M := rfl

@[simp] lemma sliceExtension_map_map {T T' : C} (f : T' ⟶ T) {M N : ((totalProj F).Fiber T)} (φ : M ⟶ N) :
    ((sliceExtension F).map f.op.toLoc).toFunctor.map φ = (pull f).map φ := rfl


/-- The inverse component at `M` of `mapComp'` of the slice extension. -/
def mcInv {T T' T'' : C} (p : T' ⟶ T) (q : T'' ⟶ T') (pq : T'' ⟶ T) (h : q ≫ p = pq)
    (M : ((totalProj F).Fiber T)) : (pull q).obj ((pull p).obj M) ⟶ (pull pq).obj M :=
  ((sliceExtension F).mapComp' p.op.toLoc q.op.toLoc pq.op.toLoc
    (by subst h; rfl)).inv.toNatTrans.app M



/-- The comparison arrow `(s f₁)^* M ⟶ f₁^* M` is the unique factor through the lift over `f₁`. -/
@[reassoc]
lemma mcHom_cart {X₁ Y Y' : C} (M : ((totalProj F).Fiber X₁)) (f₁ : Y ⟶ X₁) (s : Y' ⟶ Y)
    (sf₁ : Y' ⟶ X₁) (h₁ : s ≫ f₁ = sf₁) :
    (mcHomE f₁ s sf₁ h₁ M).1 ≫ cartesianLift[s, (pull f₁).obj M] =
      IsStronglyCartesian.map (totalProj F) f₁ cartesianLift[f₁, M] h₁.symm cartesianLift[sf₁, M] := by
  have := IsStronglyCartesian.map_isHomLift (totalProj F) f₁ cartesianLift[f₁, M] h₁.symm cartesianLift[sf₁, M]
  have := cart_isStronglyCartesian (F := F) s ((pull f₁).obj M)
  have := cart_isStronglyCartesian (F := F) f₁ M
  haveI hmcId : IsHomLift (totalProj F) (𝟙 Y') (mcHomE f₁ s sf₁ h₁ M).1 :=
    (mcHomE f₁ s sf₁ h₁ M).2
  have hmc : IsHomLift (totalProj F) s
      ((mcHomE f₁ s sf₁ h₁ M).1 ≫ cartesianLift[s, (pull f₁).obj M]) :=
    IsHomLift.comp_lift_id_left (totalProj F) s
      cartesianLift[s, (pull f₁).obj M] (mcHomE f₁ s sf₁ h₁ M).1
  refine IsStronglyCartesian.ext (totalProj F) f₁ cartesianLift[f₁, M] s ?_
  rw [Category.assoc, mcHom_fac]
  exact (IsStronglyCartesian.fac (totalProj F) f₁ cartesianLift[f₁, M] h₁.symm cartesianLift[sf₁, M]).symm

section SlicePullbacks

variable {Y : Over S} {X₁ X₂ : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S}

instance cartesianLift_isStronglyCartesian {Y : Over S} {X₁ : C} {w₁ : X₁ ⟶ S}
    (f₁ : Y ⟶ Over.mk w₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    IsStronglyCartesian (totalProj F) f₁.left (cartesianLift x₁ f₁) :=
  have : IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget F)
      ((Pseudofunctor.CoGrothendieck.forget F).map (cartesianLift x₁ f₁)) (cartesianLift x₁ f₁) :=
    isStronglyCartesian_homCartesianLift _ _
  isStronglyCartesian_comp_forget (Pseudofunctor.CoGrothendieck.forget F) (cartesianLift x₁ f₁)




/-!
The inverse comparison, followed by the canonical Grothendieck Cartesian lift of `x₁`
along `f₁`, is the canonical lift of the strict-fibre object
`SliceExtension.mk w₁ x₁` along `f₁.left`.
-/



instance cgHom_isHomLiftEff (a b : ∫ᶜ F) (f : a.base ⟶ b.base)
    (u : a.fiber ⟶ (F.map f.op.toLoc).toFunctor.obj b.fiber) :
    IsHomLift (totalProj F) f.left ((CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := a) (Y := b) f u)) :=
  inferInstanceAs (IsHomLift (totalProj F) ((totalProj F).map ((CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := a) (Y := b) f u))) _)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison `(g f₁)^* x₁ ⟶ f₁^* x₁` of `F`, conjugated by `isoP`, is the unique factor through the lift over `f₁`. -/
lemma isoP_inv_cgHom {Y'' : Over S} (f₁ : Y ⟶ Over.mk w₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩)
    (g : Y'' ⟶ Y) (gf₁ : Y'' ⟶ Over.mk w₁) (h₁ : g ≫ f₁ = gf₁) :
    (isoP gf₁ x₁).inv.1 ≫
        (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨Y'', (F.map gf₁.op.toLoc).toFunctor.obj x₁⟩) (Y := ⟨Y, (F.map f₁.op.toLoc).toFunctor.obj x₁⟩) g ((F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by subst h₁; rfl)).hom.toNatTrans.app
            x₁)) =
      (letI := cart_isStronglyCartesian (F := F) f₁.left (SliceExtension.mk w₁ x₁)
       letI := (cart_isStronglyCartesian (F := F) gf₁.left (SliceExtension.mk w₁ x₁)).toIsHomLift
       IsStronglyCartesian.map (totalProj F) f₁.left cartesianLift[f₁.left, SliceExtension.mk w₁ x₁]
         (congrArg Over.Hom.left h₁.symm : gf₁.left = g.left ≫ f₁.left)
         cartesianLift[gf₁.left, SliceExtension.mk w₁ x₁]) ≫ (isoP f₁ x₁).inv.1 := by
  letI := cart_isStronglyCartesian (F := F) f₁.left (SliceExtension.mk w₁ x₁)
  letI := (cart_isStronglyCartesian (F := F) gf₁.left (SliceExtension.mk w₁ x₁)).toIsHomLift
  have he : gf₁.left = g.left ≫ f₁.left := congrArg Over.Hom.left h₁.symm
  have hmap := IsStronglyCartesian.map_isHomLift (totalProj F) f₁.left
    cartesianLift[f₁.left, SliceExtension.mk w₁ x₁] he cartesianLift[gf₁.left, SliceExtension.mk w₁ x₁]
  have hcart : IsStronglyCartesian (totalProj F) f₁.left
      (show ((SliceExtension.mk Y.hom ((F.map f₁.op.toLoc).toFunctor.obj x₁))).1 ⟶
        (⟨Over.mk w₁, x₁⟩ : ∫ᶜ F) from cartesianLift x₁ f₁) :=
    cartesianLift_isStronglyCartesian (F := F) f₁ x₁
  haveI hInvGf : IsHomLift (totalProj F) (𝟙 Y''.left) (isoP gf₁ x₁).inv.1 :=
    (isoP gf₁ x₁).inv.2
  haveI hInvF : IsHomLift (totalProj F) (𝟙 Y.left) (isoP f₁ x₁).inv.1 :=
    (isoP f₁ x₁).inv.2
  refine @IsStronglyCartesian.ext _ _ _ _ (totalProj F) _ _ _ _ f₁.left
    (show ((SliceExtension.mk Y.hom ((F.map f₁.op.toLoc).toFunctor.obj x₁))).1 ⟶
        (⟨Over.mk w₁, x₁⟩ : ∫ᶜ F) from cartesianLift x₁ f₁) hcart _ _ g.left _ _
    (by
      exact IsHomLift.comp_lift_id_left (totalProj F) g.left
        (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk
          (X := ⟨Y'', (F.map gf₁.op.toLoc).toFunctor.obj x₁⟩)
          (Y := ⟨Y, (F.map f₁.op.toLoc).toFunctor.obj x₁⟩) g
          ((F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by subst h₁; rfl)).hom.toNatTrans.app
            x₁))
        (isoP gf₁ x₁).inv.1)
    (by
      exact IsHomLift.comp_lift_id_right (totalProj F) g.left
        (IsStronglyCartesian.map (totalProj F) f₁.left
          cartesianLift[f₁.left, SliceExtension.mk w₁ x₁] he
          cartesianLift[gf₁.left, SliceExtension.mk w₁ x₁])
        (isoP f₁ x₁).inv.1) ?_
  have k1 := mk_pullHom (G := F) (x₁ := x₁) (x₂ := x₁) (f₁ := f₁) (f₂ := f₁) (𝟙 _) g gf₁ gf₁ h₁ h₁
  rw [pullHom_id'] at k1
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => (isoP gf₁ x₁).inv.1 ≫ t) k1.symm).trans ?_
  refine (isoP_inv_fac gf₁ x₁).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun t =>
    IsStronglyCartesian.map (totalProj F) f₁.left cartesianLift[f₁.left, SliceExtension.mk w₁ x₁]
      he cartesianLift[gf₁.left, SliceExtension.mk w₁ x₁] ≫ t) (isoP_inv_fac f₁ x₁)).symm
  exact (IsStronglyCartesian.fac (totalProj F) f₁.left
    cartesianLift[f₁.left, SliceExtension.mk w₁ x₁] he cartesianLift[gf₁.left, SliceExtension.mk w₁ x₁]).symm

end SlicePullbacks

variable {X₁ X₂ Y : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S} {x₁ : F.obj ⟨op (Over.mk w₁)⟩}
  {x₂ : F.obj ⟨op (Over.mk w₂)⟩}

/-- The fibre morphisms of `F` over `(Y, f₁ ≫ w₁)` between the pullbacks of `x₁` and `x₂`. -/
abbrev FibHom (x₁ : F.obj ⟨op (Over.mk w₁)⟩) (x₂ : F.obj ⟨op (Over.mk w₂)⟩) (f₁ : Y ⟶ X₁)
    (f₂ : Y ⟶ X₂) (h : f₂ ≫ w₂ = f₁ ≫ w₁) :=
  (F.map (Over.homMk (U := Over.mk (f₁ ≫ w₁)) (V := Over.mk w₁) f₁ rfl).op.toLoc).toFunctor.obj
      x₁ ⟶
    (F.map (Over.homMk (U := Over.mk (f₁ ≫ w₁)) (V := Over.mk w₂) f₂ h).op.toLoc).toFunctor.obj x₂

@[reassoc (attr := simp)]
lemma lam_fac (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂) (h : f₂ ≫ w₂ = f₁ ≫ w₁) (v : FibHom x₁ x₂ f₁ f₂ h) :
    (lam (Over.homMk (U := Over.mk (f₁ ≫ w₁)) (V := Over.mk w₁) f₁ rfl)
        (Over.homMk (U := Over.mk (f₁ ≫ w₁)) (V := Over.mk w₂) f₂ h) v).1 ≫
      cartesianLift[f₂, SliceExtension.mk w₂ x₂] =
        Pseudofunctor.CoGrothendieck.Hom.mk
          (X := ((pull f₁).obj (SliceExtension.mk w₁ x₁)).1)
          (Y := (SliceExtension.mk w₂ x₂).1) (Over.homMk f₂ h) v := by
  refine (lamG_fac _ _ _).trans ?_
  rw [isoP_homMk_inv_fst]
  exact Category.id_comp _

/-- Restriction commutes with `lam`: the restriction maps of the slice extension are those of
`F`. -/
lemma pullHom_lam {Y' : C} (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂) (h : f₂ ≫ w₂ = f₁ ≫ w₁)
    (v : FibHom x₁ x₂ f₁ f₂ h) (s : Y' ⟶ Y) (sf₁ : Y' ⟶ X₁) (sf₂ : Y' ⟶ X₂)
    (h₁ : s ≫ f₁ = sf₁) (h₂ : s ≫ f₂ = sf₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension F)
      (lam (Over.homMk (U := Over.mk (f₁ ≫ w₁)) (V := Over.mk w₁) f₁ rfl)
        (Over.homMk (U := Over.mk (f₁ ≫ w₁)) (V := Over.mk w₂) f₂ h) v) s sf₁ sf₂ h₁ h₂ =
      lam (Over.homMk (U := Over.mk (sf₁ ≫ w₁)) (V := Over.mk w₁) sf₁ rfl)
        (Over.homMk (U := Over.mk (sf₁ ≫ w₁)) (V := Over.mk w₂) sf₂ (by subst h₁ h₂; simp [h]))
        (pullHom (F := F) v
          (Over.homMk (U := Over.mk (sf₁ ≫ w₁)) (V := Over.mk (f₁ ≫ w₁)) s (by subst h₁; simp))
          (Over.homMk (U := Over.mk (sf₁ ≫ w₁)) (V := Over.mk w₁) sf₁ rfl)
          (Over.homMk (U := Over.mk (sf₁ ≫ w₁)) (V := Over.mk w₂) sf₂ (by subst h₁ h₂; simp [h]))
          (by subst h₁; ext; simp)
          (by subst h₂; ext; simp)) := by
  subst h₁ h₂
  let f₁' : Over.mk (f₁ ≫ w₁) ⟶ Over.mk w₁ := Over.homMk f₁ rfl
  let f₂' : Over.mk (f₁ ≫ w₁) ⟶ Over.mk w₂ := Over.homMk f₂ h
  let sf₁' : Over.mk ((s ≫ f₁) ≫ w₁) ⟶ Over.mk w₁ := Over.homMk (s ≫ f₁) rfl
  let sf₂' : Over.mk ((s ≫ f₁) ≫ w₁) ⟶ Over.mk w₂ := Over.homMk (s ≫ f₂) (by simp [h])
  let s' : Over.mk ((s ≫ f₁) ≫ w₁) ⟶ Over.mk (f₁ ≫ w₁) := Over.homMk s (by simp)
  have hs₁ : s' ≫ f₁' = sf₁' := by ext; simp [s', f₁', sf₁']
  have hs₂ : s' ≫ f₂' = sf₂' := by ext; simp [s', f₂', sf₂']
  have hLHS : (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension F)
      (lam f₁' f₂' v) s (s ≫ f₁) (s ≫ f₂) rfl rfl).1 ≫
        cartesianLift[s ≫ f₂, SliceExtension.mk w₂ x₂] =
      ((mcHomE f₁ s (s ≫ f₁) rfl (SliceExtension.mk w₁ x₁)).1 ≫
        cartesianLift[s, (pull f₁).obj (SliceExtension.mk w₁ x₁)]) ≫
      Pseudofunctor.CoGrothendieck.Hom.mk
        (X := ((pull f₁).obj (SliceExtension.mk w₁ x₁)).1)
        (Y := (SliceExtension.mk w₂ x₂).1) f₂' v := by
    change ((mcHomE f₁ s (s ≫ f₁) rfl (SliceExtension.mk w₁ x₁)).1 ≫
      ((pull s).map (lam f₁' f₂' v)).1 ≫
      (((sliceExtension F).mapComp' f₂.op.toLoc s.op.toLoc (s ≫ f₂).op.toLoc rfl).inv.toNatTrans.app
        (SliceExtension.mk w₂ x₂)).1) ≫ cartesianLift[s ≫ f₂, SliceExtension.mk w₂ x₂] = _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((mcHomE f₁ s (s ≫ f₁) rfl (SliceExtension.mk w₁ x₁)).1 ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (((pull s).map (lam f₁' f₂' v)).1 ≫ ·)
      (mcInv_fac f₂ s (s ≫ f₂) rfl (SliceExtension.mk w₂ x₂))).trans ?_
    refine (pullMap_fac_assoc s (lam f₁' f₂' v) cartesianLift[f₂, SliceExtension.mk w₂ x₂]).trans ?_
    exact congrArg (cartesianLift[s, (pull f₁).obj (SliceExtension.mk w₁ x₁)] ≫ ·)
      (lam_fac f₁ f₂ h v)
  have hMid : (mcHomE f₁ s (s ≫ f₁) rfl (SliceExtension.mk w₁ x₁)).1 ≫
      cartesianLift[s, (pull f₁).obj (SliceExtension.mk w₁ x₁)] =
      Pseudofunctor.CoGrothendieck.Hom.mk
        (X := ((pull (s ≫ f₁)).obj (SliceExtension.mk w₁ x₁)).1)
        (Y := ((pull f₁).obj (SliceExtension.mk w₁ x₁)).1) s'
        ((F.mapComp' f₁'.op.toLoc s'.op.toLoc sf₁'.op.toLoc (by rw [← hs₁]; rfl)).hom.toNatTrans.app x₁) := by
    have h1 := mcHom_cart (F := F) (SliceExtension.mk w₁ x₁) f₁ s (s ≫ f₁) rfl
    have h2 := isoP_inv_cgHom (F := F) f₁' x₁ s' sf₁' hs₁
    have hInv₁ : (isoP f₁' x₁).inv.1 = 𝟙 _ := isoP_homMk_inv_fst f₁ x₁
    have hInv₂ : (isoP sf₁' x₁).inv.1 = 𝟙 _ := isoP_homMk_inv_fst (s ≫ f₁) x₁
    refine h1.trans ?_
    refine (Category.comp_id _).symm.trans ?_
    refine (congrArg (fun t => _ ≫ t) hInv₁.symm).trans ?_
    refine h2.symm.trans ?_
    rw [hInv₂]
    exact Category.id_comp _
  have hRHS : (lam sf₁' sf₂' (pullHom (F := F) v s' sf₁' sf₂' hs₁ hs₂)).1 ≫
      cartesianLift[s ≫ f₂, SliceExtension.mk w₂ x₂] =
      Pseudofunctor.CoGrothendieck.Hom.mk
        (X := ((pull (s ≫ f₁)).obj (SliceExtension.mk w₁ x₁)).1)
        (Y := ((pull f₁).obj (SliceExtension.mk w₁ x₁)).1) s'
        ((F.mapComp' f₁'.op.toLoc s'.op.toLoc sf₁'.op.toLoc (by rw [← hs₁]; rfl)).hom.toNatTrans.app x₁) ≫
      Pseudofunctor.CoGrothendieck.Hom.mk
        (X := ((pull f₁).obj (SliceExtension.mk w₁ x₁)).1)
        (Y := (SliceExtension.mk w₂ x₂).1) f₂' v := by
    rw [lam_fac]
    exact mk_pullHom (G := F) v s' sf₁' sf₂' hs₁ hs₂
  exact @ext_of_cart _ _ _ _ _
    ((pull (s ≫ f₁)).obj (SliceExtension.mk w₁ x₁))
    ((pull (s ≫ f₂)).obj (SliceExtension.mk w₂ x₂)) _ _ (s ≫ f₂)
    cartesianLift[s ≫ f₂, SliceExtension.mk w₂ x₂]
    (cart_isStronglyCartesian (F := F) (s ≫ f₂) (SliceExtension.mk w₂ x₂)) _ _
    (hLHS.trans ((congrArg (· ≫ _) hMid).trans hRHS.symm))


/-- Identify the restricted hom-types by the fibre inclusion and the comparison of lifts. -/
def sliceHomEquiv {T : C} (g : T ⟶ S) (x y : F.obj ⟨op (Over.mk g)⟩) (X : Over T) :
    ((Over.iteratedSliceBackward (Over.mk g)).op ⋙ F.presheafHom x y).obj (op X) ≃
      ((sliceExtension F).presheafHom (SliceExtension.mk g x) (SliceExtension.mk g y)).obj (op X) :=
  let f : Over.mk (X.hom ≫ g) ⟶ Over.mk g := Over.homMk X.hom rfl
  (Functor.FullyFaithful.ofFullyFaithful (inclFibre X.left (X.hom ≫ g))).homEquiv.trans
    (Iso.homCongr (isoP f x) (isoP f y))

/-- The identification of morphisms of the slice extension over `(T, g)` with morphisms of `F`
commutes with restriction. -/
lemma inclFibre_map_presheafHom_map {T : C} (g : T ⟶ S) (x y : F.obj ⟨op (Over.mk g)⟩)
    {X Y : Over T} (f : X ⟶ Y)
    (z : ((Over.iteratedSliceBackward (Over.mk g)).op ⋙ F.presheafHom x y).obj (op Y)) :
    sliceHomEquiv g x y X (((Over.iteratedSliceBackward (Over.mk g)).op ⋙ F.presheafHom x y).map f.op z) =
      ((sliceExtension F).presheafHom (SliceExtension.mk g x) (SliceExtension.mk g y)).map f.op
        (sliceHomEquiv g x y Y z) :=
  (pullHom_lam (F := F) (x₁ := x) (x₂ := y) Y.hom Y.hom rfl z
    f.left X.hom X.hom (Over.w f) (Over.w f)).symm

variable (J : GrothendieckTopology C)

/-- For two objects of the slice extension over `T` with the same structure map `g`, the
presheaf of morphisms is the presheaf of morphisms of `F` over `(T, g)`, transported along
`C/T ≌ (C/S)/(T, g)`; so it is a sheaf when `F` is a prestack. -/
lemma isSheaf_presheafHom_of_eq {T : C} (g : T ⟶ S) (x y : F.obj ⟨op (Over.mk g)⟩)
    (hF : F.IsPrestack (J.over S)) :
    Presieve.IsSheaf (J.over T)
      ((sliceExtension F).presheafHom (SliceExtension.mk g x) (SliceExtension.mk g y)) := by
  have h₀ : Presieve.IsSheaf ((J.over S).over (Over.mk g)) (F.presheafHom x y) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (hF.isSheaf x y)
  have : (Over.mk g).iteratedSliceBackward.IsContinuous (J.over T)
      ((J.over S).over (Over.mk g)) :=
    inferInstanceAs ((Over.mk g).iteratedSliceBackward.IsContinuous (J.over (Over.mk g).left) _)
  have h₁ : Presieve.IsSheaf (J.over T)
      ((Over.iteratedSliceBackward (Over.mk g)).op ⋙ F.presheafHom x y) :=
    Functor.op_comp_isSheaf_of_isSheaf_type _ _ h₀
  intro U R hR
  exact Presieve.isSheafFor_of_nat_equiv
    (P₁ := (Over.iteratedSliceBackward (Over.mk g)).op ⋙ F.presheafHom x y)
    (sliceHomEquiv g x y)
    (fun _ _ f z => inclFibre_map_presheafHom_map g x y f z) (h₁ R hR)



end Dictionary



end HodgeAtoms.Stack
