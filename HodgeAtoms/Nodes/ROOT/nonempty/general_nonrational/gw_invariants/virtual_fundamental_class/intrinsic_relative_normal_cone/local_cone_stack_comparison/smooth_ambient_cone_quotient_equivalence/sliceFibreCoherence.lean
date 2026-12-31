module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_cartesian_lift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_inv_fac
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pull_map_inclFibre

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

section SliceExtensionHelpers

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (F : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{0, 1})

private lemma cancel_mid {C : Type*} [Category* C] {W X Y Z : C}
    (a : W ⟶ X) (b : X ≅ Y) (c : Y ≅ Z) :
    (a ≫ b.hom ≫ c.hom) ≫ (c.inv ≫ b.inv) = a := by
  simp

/-- `SliceExtension.pull` on a morphism in the image of `inclFibre` equals `inclFibre` applied to
the slice restriction along `Over.homMk f rfl`. -/
lemma pull_map_inclFibre {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    {x₁ x₂ : F.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (SliceExtension.pull (F := F) f).map
        (((inclFibre (F := F) T g).map u : SliceExtension.mk (F := F) g x₁ ⟶ SliceExtension.mk (F := F) g x₂)) =
      (inclFibre (F := F) T' (f ≫ g)).map
        ((F.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map u) :=
  Stack.pull_map_inclFibre f g u

/-- `SliceExtension.pullIdApp` on `SliceExtension.mk g x` agrees with `F.mapId`. -/
lemma pullIdApp_mk {T : Scheme.{0}} (g : T ⟶ X) (x : F.obj ⟨op (Over.mk g)⟩) :
    (isoP (F := F) (𝟙 (Over.mk g)) x).hom ≫
        (SliceExtension.pullIdApp (F := F) (SliceExtension.mk (F := F) g x)).hom =
      (inclFibre (F := F) T g).map ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x) := by
  apply SliceExtension.hom_ext
  have hL : ((isoP (F := F) (𝟙 (Over.mk g)) x).hom ≫
      (SliceExtension.pullIdApp (F := F) (SliceExtension.mk (F := F) g x)).hom).1 =
      cartesianLift x (𝟙 (Over.mk g)) := by
    erw [SliceExtension.comp_val, pullIdApp_hom_val]
    exact isoP_hom_fac (F := F) (𝟙 (Over.mk g)) x
  have hR : ((inclFibre (F := F) T g).map ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x)).1 =
      cartesianLift x (𝟙 (Over.mk g)) := by
    have hι : ((inclFibre (F := F) T g).map ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x)).1 =
        (ι F (Over.mk g)).map ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x) :=
      CategoryTheory.Functor.Fiber.inducedFunctor_comp_map
        (p := totalProj F) (S := T) (F := ι F (Over.mk g))
        (congrArg (fun G => G ⋙ Over.forget X)
          (Pseudofunctor.CoGrothendieck.comp_const F (Over.mk g))) _
    rw [hι]
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      exact Cat.Hom.hom_inv_id_toNatTrans_app (F.mapId ⟨op (Over.mk g)⟩) x
  exact hL.trans hR.symm

/-- `SliceExtension.pullCompComponent` on `SliceExtension.mk g x` agrees with `F.mapComp`. -/
lemma pullCompComponent_mk {T₀ T₁ T₂ : Scheme.{0}} {g₀ : T₀ ⟶ X} {g₁ : T₁ ⟶ X} {g₂ : T₂ ⟶ X}
    (f₁ : Over.mk g₁ ⟶ Over.mk g₀) (f₂ : Over.mk g₂ ⟶ Over.mk g₁)
    (x : F.obj ⟨op (Over.mk g₀)⟩) :
    (isoP (F := F) (f₂ ≫ f₁) x).hom ≫
        (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left (SliceExtension.mk (F := F) g₀ x)).hom =
      (inclFibre (F := F) T₂ g₂).map ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) ≫
        (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)).hom ≫
        (SliceExtension.pull (F := F) f₂.left).map (isoP (F := F) f₁ x).hom := by
  let a0 := SliceExtension.mk (F := F) g₀ x
  have s1 := isoP_inv_fac (F := F) (f₂ ≫ f₁) x
  have s2 := pullCompComponent_inv_fac (F := F) f₁.left f₂.left a0
  have s3 := pullMap_fac (F := F) f₂.left (isoP (F := F) f₁ x).inv
  have s4 := isoP_inv_fac (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)
  have s5 := isoP_inv_fac (F := F) f₁ x
  let ψ : ((SliceExtension.pull (F := F) f₂.left).obj ((SliceExtension.pull (F := F) f₁.left).obj a0)).1 ⟶
      (⟨Over.mk g₀, x⟩ : ∫ᶜ F) :=
    (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv.1 ≫
      (isoP (F := F) (f₂ ≫ f₁) x).inv.1 ≫ cartesianLift x (f₂ ≫ f₁)
  have hψ_cart : ψ = _ :=
    (congrArg ((SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv.1 ≫ ·) s1).trans s2
  have : CategoryTheory.Functor.IsStronglyCartesian (totalProj F) (f₂.left ≫ f₁.left) ψ := by
    rw [hψ_cart]
    exact cart_comp_isStronglyCartesian (F := F) f₁.left f₂.left a0
  have hψ_eq1 : ψ = ((SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv ≫
      (isoP (F := F) (f₂ ≫ f₁) x).inv).1 ≫ cartesianLift x (f₂ ≫ f₁) :=
    (Category.assoc _ _ _).symm
  have hψ_eq2 : ψ =
      ((SliceExtension.pull (F := F) f₂.left).map (isoP (F := F) f₁ x).inv ≫
        (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)).inv).1 ≫
        cartesianLift ((F.map f₁.op.toLoc).toFunctor.obj x) f₂ ≫ cartesianLift x f₁ := by
    rw [hψ_cart, ← s5, ← Category.assoc, ← s3, Category.assoc]
    erw [← s4]
    change _ = (((SliceExtension.pull (F := F) f₂.left).map (isoP (F := F) f₁ x).inv).1 ≫
        (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)).inv.1) ≫
      cartesianLift ((F.map f₁.op.toLoc).toFunctor.obj x) f₂ ≫ cartesianLift x f₁
    simp only [Category.assoc]
  refine SliceExtension.ext_of_cart (f₂.left ≫ f₁.left) ψ ?_
  have hL : ((isoP (F := F) (f₂ ≫ f₁) x).hom ≫
      (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).hom).1 ≫ ψ =
      cartesianLift x (f₂ ≫ f₁) := by
    rw [hψ_eq1, ← Category.assoc]
    change (((isoP (F := F) (f₂ ≫ f₁) x).hom ≫
        (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).hom) ≫
        ((SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv ≫
        (isoP (F := F) (f₂ ≫ f₁) x).inv)).1 ≫ cartesianLift x (f₂ ≫ f₁) = _
    have hcancel : ((isoP (F := F) (f₂ ≫ f₁) x).hom ≫
        (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).hom) ≫
        ((SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv ≫
        (isoP (F := F) (f₂ ≫ f₁) x).inv) = 𝟙 _ := by
      rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rw [hcancel]
    exact Category.id_comp _
  have hR : (((inclFibre (F := F) T₂ g₂).map
      ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x)) ≫
      (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)).hom ≫
      (SliceExtension.pull (F := F) f₂.left).map (isoP (F := F) f₁ x).hom).1 ≫ ψ =
      cartesianLift x (f₂ ≫ f₁) := by
    rw [hψ_eq2, ← Category.assoc]
    change ((((inclFibre (F := F) T₂ g₂).map
        ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x)) ≫
        (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)).hom ≫
        (SliceExtension.pull (F := F) f₂.left).map (isoP (F := F) f₁ x).hom) ≫
        ((SliceExtension.pull (F := F) f₂.left).map (isoP (F := F) f₁ x).inv ≫
        (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)).inv)).1 ≫
        cartesianLift ((F.map f₁.op.toLoc).toFunctor.obj x) f₂ ≫ cartesianLift x f₁ = _
    have hcancel : (((inclFibre (F := F) T₂ g₂).map
        ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x)) ≫
        (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)).hom ≫
        (SliceExtension.pull (F := F) f₂.left).map (isoP (F := F) f₁ x).hom) ≫
        ((SliceExtension.pull (F := F) f₂.left).map (isoP (F := F) f₁ x).inv ≫
        (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x)).inv) =
        (inclFibre (F := F) T₂ g₂).map
          ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) :=
      cancel_mid
        ((inclFibre (F := F) T₂ g₂).map ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x))
        (isoP (F := F) f₂ ((F.map f₁.op.toLoc).toFunctor.obj x))
        ((SliceExtension.pull (F := F) f₂.left).mapIso (isoP (F := F) f₁ x))
    rw [hcancel]
    erw [cartesianLift_comp_cartesianLift (G := F) f₂ f₁ (f₂ ≫ f₁) rfl]
    have hι : ((inclFibre (F := F) T₂ g₂).map ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x)).1 =
        (ι F (Over.mk g₂)).map ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) :=
      CategoryTheory.Functor.Fiber.inducedFunctor_comp_map
        (p := totalProj F) (S := T₂) (F := ι F (Over.mk g₂))
        (congrArg (fun G => G ⋙ Over.forget X)
          (Pseudofunctor.CoGrothendieck.comp_const F (Over.mk g₂))) _
    rw [hι]
    rw [ι_map_comp_cgHom]
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id, Pseudofunctor.mapComp'_eq_mapComp]
      exact Cat.Hom.hom_inv_id_toNatTrans_app (F.mapComp f₁.op.toLoc f₂.op.toLoc) x
  exact hL.trans hR.symm

/-- `SliceExtension.pullCompComponent` specialized to `Over.homMk` morphisms. -/
private lemma pullCompComponent_homMk {T₀ T₁ T₂ : Scheme.{0}} (f₁ : T₁ ⟶ T₀) (f₂ : T₂ ⟶ T₁) (g₀ : T₀ ⟶ X)
    (x : F.obj ⟨op (Over.mk g₀)⟩) :
    let f1 : Over.mk (f₁ ≫ g₀) ⟶ Over.mk g₀ := Over.homMk f₁ rfl
    let f2 : Over.mk (f₂ ≫ f₁ ≫ g₀) ⟶ Over.mk (f₁ ≫ g₀) := Over.homMk f₂ rfl
    (isoP (F := F) (f2 ≫ f1) x).hom ≫
        (SliceExtension.pullCompComponent (F := F) f₁ f₂ (SliceExtension.mk (F := F) g₀ x)).hom =
      (inclFibre (F := F) T₂ (f₂ ≫ f₁ ≫ g₀)).map ((F.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app x) := by
  intro f1 f2
  have h := pullCompComponent_mk F f1 f2 x
  have h1 : (isoP (F := F) f1 x).hom = 𝟙 _ := isoP_homMk_hom (F := F) f₁ x
  have h2 : (isoP (F := F) f2 ((F.map f1.op.toLoc).toFunctor.obj x)).hom = 𝟙 _ :=
    isoP_homMk_hom (F := F) f₂ _
  rw [h1, h2] at h
  have h1' : (SliceExtension.pull (F := F) f2.left).map
      (𝟙 (SliceExtension.mk (Over.mk (f₁ ≫ g₀)).hom ((F.map f1.op.toLoc).toFunctor.obj x))) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  erw [h1', Category.comp_id, Category.comp_id] at h
  exact h

/-- `SliceExtension.toStackInGroupoids.toSchPseudofunctor.mapComp` applied to an object in the
image of `inclFibre`, expressed directly in terms of `F.mapComp`. -/
lemma pullComp_hom_app_mk
    (hG : ∀ T : (Over X)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over X))
    {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁) (g₀ : T₀ ⟶ X)
    (x : F.obj ⟨op (Over.mk g₀)⟩)
    (hdom : (inclFibre (F := F) T₂ (g ≫ f ≫ g₀)).obj
        ((F.map ((Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc ≫
          (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc)).toFunctor.obj x) =
      ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
        ((inclFibre (F := F) T₀ g₀).obj x))
    (hcod : (inclFibre (F := F) T₂ (g ≫ f ≫ g₀)).obj
        ((F.map (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc).toFunctor.obj
          ((F.map (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc).toFunctor.obj x)) =
      ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((inclFibre (F := F) T₀ g₀).obj x))) :
    eqToHom hdom ≫
      ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((inclFibre (F := F) T₀ g₀).obj x) =
    (inclFibre (F := F) T₂ (g ≫ f ≫ g₀)).map
      ((F.mapComp (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc
        (Over.homMk g rfl : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀)).op.toLoc).hom.toNatTrans.app x) ≫
    eqToHom hcod := by
  have h := pullCompComponent_homMk F f g g₀ x
  dsimp only at h
  rw [isoP_hom] at h
  have hmc : ((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((inclFibre (F := F) T₀ g₀).obj x) =
      (SliceExtension.pullCompComponent (F := F) f g ((inclFibre (F := F) T₀ g₀).obj x)).hom :=
    SliceExtension.pullComp_hom_app (F := F) f g _
  rw [hmc]
  conv_rhs => rw [eqToHom_refl, Category.comp_id]
  exact h

end SliceExtensionHelpers

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
