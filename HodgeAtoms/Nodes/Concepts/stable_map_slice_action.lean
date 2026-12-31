module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_1
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_2
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberMap
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiber_pull_obj
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v







/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/














/-- Pure total-category step for `StrictSliceGroupAction.fiber_pullComp`: given abstract morphisms
satisfying the Cartesian lift factorizations, the composite equals the acted composite lift. -/
theorem StrictSliceGroupAction.fiber_pullComp_aux {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F)
    {a a₁ a₂ a₂' ax₁ ax₂ ax₂_act ax₂' : Pseudofunctor.CoGrothendieck F}
    {g₀ : (yonedaGrp.obj T).obj (op a.base)}
    {g₁ : (yonedaGrp.obj T).obj (op a₁.base)}
    {g₂ : (yonedaGrp.obj T).obj (op a₂.base)}
    {g₂' : (yonedaGrp.obj T).obj (op a₂'.base)}
    (heq_h : ax₁ = act.totalObj a₁ g₁)
    (heq_h' : ax₂_act = act.totalObj a₂ g₂)
    (heq_comp : ax₂' = act.totalObj a₂' g₂')
    (m_comp : a₂' ⟶ a₂)
    (m_pull : ax₂_act ⟶ ax₂)
    (lift_h : ax₁ ⟶ act.totalObj a g₀)
    (lift_h' : ax₂ ⟶ ax₁)
    (lift_comp : ax₂' ⟶ act.totalObj a g₀)
    (lift_h'_act : ax₂_act ⟶ act.totalObj a₁ g₁)
    (lift_h_a : a₁ ⟶ a)
    (lift_h'_a : a₂ ⟶ a₁)
    (lift_comp_a : a₂' ⟶ a)
    (hcomp_g : (yonedaGrp.obj T).map m_comp.base.op g₂ = g₂')
    (hg_h : (yonedaGrp.obj T).map lift_h_a.base.op g₀ = g₁)
    (hg_h' : (yonedaGrp.obj T).map lift_h'_a.base.op g₁ = g₂)
    (hg_comp : (yonedaGrp.obj T).map lift_comp_a.base.op g₀ = g₂')
    (hch : act.totalMap lift_h_a hg_h = eqToHom heq_h.symm ≫ lift_h)
    (hch' : act.totalMap lift_h'_a hg_h' = eqToHom heq_h'.symm ≫ lift_h'_act)
    (hcc : act.totalMap lift_comp_a hg_comp = eqToHom heq_comp.symm ≫ lift_comp)
    (hfac_pull : m_pull ≫ lift_h' = lift_h'_act ≫ eqToHom heq_h.symm)
    (hfac_a : m_comp ≫ lift_h'_a ≫ lift_h_a = lift_comp_a) :
    eqToHom heq_comp ≫ act.totalMap m_comp hcomp_g ≫
      eqToHom heq_h'.symm ≫ m_pull ≫ lift_h' ≫ lift_h = lift_comp := by
  have hstep1 :
      eqToHom heq_h'.symm ≫ m_pull ≫ lift_h' ≫ lift_h =
        act.totalMap lift_h'_a hg_h' ≫ act.totalMap lift_h_a hg_h := by
    rw [← Category.assoc m_pull lift_h' lift_h, hfac_pull, Category.assoc,
      ← Category.assoc (eqToHom heq_h'.symm), hch'.symm, hch.symm]
  have hg_hh' : (yonedaGrp.obj T).map (lift_h'_a ≫ lift_h_a).base.op g₀ = g₂ := by
    change (yonedaGrp.obj T).map (lift_h'_a.base ≫ lift_h_a.base).op g₀ = g₂
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg _ hg_h).trans hg_h'
  have hg_all : (yonedaGrp.obj T).map (m_comp ≫ lift_h'_a ≫ lift_h_a).base.op g₀ = g₂' := by
    change (yonedaGrp.obj T).map (m_comp.base ≫ (lift_h'_a ≫ lift_h_a).base).op g₀ = g₂'
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg _ hg_hh').trans hcomp_g
  rw [hstep1, ← act.totalMap_comp lift_h'_a lift_h_a hg_h' hg_h hg_hh',
    ← act.totalMap_comp m_comp (lift_h'_a ≫ lift_h_a) hcomp_g hg_hh' hg_all,
    act.totalMap_congr hfac_a hg_all hg_comp, hcc, ← Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp]

/-- Compatibility of `act.fiberMap` with `SliceExtension.pullCompComponent`. -/
theorem StrictSliceGroupAction.fiber_pullComp {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {V₀ V₁ V₂ : Scheme.{u}} (h : V₁ ⟶ V₀) (h' : V₂ ⟶ V₁)
    (a : (totalProj F).Fiber V₀)
    {g₀ : (yonedaGrp.obj T).obj (op a.1.base)}
    {g₁ : (yonedaGrp.obj T).obj (op ((SliceExtension.pull h).obj a).1.base)}
    {g₂ : (yonedaGrp.obj T).obj (op ((SliceExtension.pull h').obj ((SliceExtension.pull h).obj a)).1.base)}
    {g₂' : (yonedaGrp.obj T).obj (op ((SliceExtension.pull (h' ≫ h)).obj a).1.base)}
    (hcomp_g : (yonedaGrp.obj T).map (SliceExtension.pullCompComponent h h' a).hom.1.base.op g₂ = g₂')
    (hph : (yonedaGrp.obj T).map
        (Over.homMk (h ≫ eqToHom a.2.symm) (by
          rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V₀ at hleft
          subst U
          change (h ≫ eqToHom (rfl : V₀ = V₀)) ≫ fU = h ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull h).obj a).1.base ⟶ a.1.base).op g₀ = g₁)
    (hph' : (yonedaGrp.obj T).map
        (Over.homMk (h' ≫ eqToHom ((SliceExtension.pull h).obj a).2.symm) (by
          rcases (SliceExtension.pull h).obj a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V₁ at hleft
          subst U
          change (h' ≫ eqToHom (rfl : V₁ = V₁)) ≫ fU = h' ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull h').obj ((SliceExtension.pull h).obj a)).1.base ⟶
          ((SliceExtension.pull h).obj a).1.base).op g₁ = g₂)
    (hpcomp : (yonedaGrp.obj T).map
        (Over.homMk ((h' ≫ h) ≫ eqToHom a.2.symm) (by
          rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V₀ at hleft
          subst U
          change ((h' ≫ h) ≫ eqToHom (rfl : V₀ = V₀)) ≫ fU = (h' ≫ h) ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull (h' ≫ h)).obj a).1.base ⟶ a.1.base).op g₀ = g₂') :
    eqToHom (act.fiber_pull_obj (h' ≫ h) a g₀ g₂' hpcomp) ≫
        act.fiberMap (SliceExtension.pullCompComponent h h' a).hom hcomp_g =
      (SliceExtension.pullCompComponent h h' (act.fiberObj a g₀)).hom ≫
        (SliceExtension.pull h').map (eqToHom (act.fiber_pull_obj h a g₀ g₁ hph)) ≫
        eqToHom (act.fiber_pull_obj h' ((SliceExtension.pull h).obj a) g₁ g₂ hph') := by
  have heq_h := act.fiber_pull_obj h a g₀ g₁ hph
  have heq_h' := act.fiber_pull_obj h' ((SliceExtension.pull h).obj a) g₁ g₂ hph'
  have heq_comp := act.fiber_pull_obj (h' ≫ h) a g₀ g₂' hpcomp
  let ax := act.fiberObj a g₀
  let a₁ := (SliceExtension.pull h).obj a
  have hmove : ∀ (G : (totalProj F).Fiber V₁ ⥤ (totalProj F).Fiber V₂)
      {x₁ x₂ : (totalProj F).Fiber V₁} {y₁ y₂ y₃ : (totalProj F).Fiber V₂}
      (e₁ : x₁ = x₂) (e₂ : G.obj x₂ = y₂) (e₃ : y₁ = y₃)
      (f : y₃ ⟶ y₂) (g : y₁ ⟶ G.obj x₁),
      eqToHom e₃ ≫ f ≫ eqToHom e₂.symm ≫ G.map (eqToHom e₁.symm) = g →
      eqToHom e₃ ≫ f = g ≫ G.map (eqToHom e₁) ≫ eqToHom e₂ := by
    intro G x₁ x₂ y₁ y₂ y₃ e₁ e₂ e₃ f g h
    subst e₁; subst e₂; subst e₃; simpa using h
  refine hmove (SliceExtension.pull h') heq_h heq_h' heq_comp _ _ ?_
  refine @SliceExtension.ext_of_cart _ _ _ F _ _ _ _ _ (h' ≫ h) _
    (SliceExtension.cart_comp_isStronglyCartesian h h' ax) _ _ ?_
  rw [SliceExtension.pullCompComponent_hom_fac]
  rcases act.fiber_cart (h' ≫ h) a g₀ g₂' hpcomp with ⟨hg_comp, hcc⟩
  rcases act.fiber_cart h a g₀ g₁ hph with ⟨hg_h, hch⟩
  rcases act.fiber_cart h' a₁ g₁ g₂ hph' with ⟨hg_h', hch'⟩
  have h_comp4 : ∀ {x₁ x₂ x₃ x₄ x₅ : (totalProj F).Fiber V₂}
      (f₁ : x₁ ⟶ x₂) (f₂ : x₂ ⟶ x₃) (f₃ : x₃ ⟶ x₄) (f₄ : x₄ ⟶ x₅),
      (f₁ ≫ f₂ ≫ f₃ ≫ f₄).1 = f₁.1 ≫ f₂.1 ≫ f₃.1 ≫ f₄.1 :=
    fun _ _ _ _ => rfl
  change (eqToHom heq_comp ≫ act.fiberMap (SliceExtension.pullCompComponent h h' a).hom hcomp_g ≫
      eqToHom heq_h'.symm ≫ (SliceExtension.pull h').map (eqToHom heq_h.symm)).1 ≫ _ = _
  rw [h_comp4, SliceExtension.eqToHom_val heq_comp, SliceExtension.eqToHom_val heq_h'.symm,
    Category.assoc, Category.assoc, Category.assoc]
  exact act.fiber_pullComp_aux
    (congrArg Subtype.val heq_h) (congrArg Subtype.val heq_h') (congrArg Subtype.val heq_comp)
    (SliceExtension.pullCompComponent h h' a).hom.1
    ((SliceExtension.pull h').map (eqToHom heq_h.symm)).1
    _ _ _ _ _ _ _ hcomp_g hg_h hg_h' hg_comp
    hch hch' hcc
    (by
      have hfac := SliceExtension.pullMap_fac h' (eqToHom heq_h.symm)
      rw [SliceExtension.eqToHom_val] at hfac
      exact hfac)
    (SliceExtension.pullCompComponent_hom_fac h h' a)




end HodgeAtoms
