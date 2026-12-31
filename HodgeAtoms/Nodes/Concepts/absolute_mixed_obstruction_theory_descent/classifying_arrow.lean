module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk

public section
open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A classifying transformation with a marked value at the identity
gives a cone of total arrows to the marked object over the test maps. -/
theorem totalClassifyingArrow {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (B : Over S) (y : F.obj ⟨op B⟩)
    (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
    (i : (c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (sliceExtension F).obj ⟨op B.left⟩ from SliceExtension.mk B.hom y)) :
    let D := (schemeStack B.left).toSchPseudofunctor
    let C := map c ⋙ sliceExtensionTotalComparison F
    ∃ ρ : C ⟶ (Functor.const D.CoGrothendieck).obj (⟨B, y⟩ : F.CoGrothendieck),
      ∀ x : D.CoGrothendieck, (ρ.app x).base.left =
        eqToHom ((map c).obj x).fiber.2 ≫ x.fiber.down.as := by
  intro D C
  let z : D.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
  have h (x : D.CoGrothendieck) : ∃ k : x ⟶ z, k.base = x.fiber.down.as :=
    exists_schemeStack_arrow x.fiber.down.as (𝟙 _) _ (Category.comp_id _)
  choose k hk using h
  let J := sliceExtensionTotalComparison F
  let a := (ι (sliceExtension F) B.left).map i.hom
  let r : C ⟶ (Functor.const D.CoGrothendieck).obj (⟨B, y⟩ : F.CoGrothendieck) :=
    { app := fun x => C.map (k x) ≫ J.map a
      naturality := by
        intro x x' f
        have he : f ≫ k x' = k x := by
          apply schemeStack_arrow_ext
          change f.base ≫ (k x').base = (k x).base
          rw [hk, hk]
          exact schemeStack_arrow_base f
        change C.map f ≫ C.map (k x') ≫ J.map a = (C.map (k x) ≫ J.map a) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← C.map_comp, he] }
  refine ⟨r, fun x => ?_⟩
  let m := (map c).map (k x) ≫ a
  have e := sliceExtensionTotalComparison_map_base_left F m
  change eqToHom ((map c).obj x).fiber.2.symm ≫ (J.map m).base.left ≫ 𝟙 B.left =
    (k x).base ≫ 𝟙 B.left at e
  have e' : eqToHom ((map c).obj x).fiber.2.symm ≫ (J.map m).base.left = x.fiber.down.as :=
    (congrArg (eqToHom ((map c).obj x).fiber.2.symm ≫ ·)
      (Category.comp_id (J.map m).base.left)).symm.trans
        (e.trans ((Category.comp_id (k x).base).trans (hk x)))
  change (J.map ((map c).map (k x)) ≫ J.map a).base.left = _
  rw [← J.map_comp]
  exact (Iso.inv_comp_eq (eqToIso ((map c).obj x).fiber.2)).mp e'

end HodgeAtoms.Stack
