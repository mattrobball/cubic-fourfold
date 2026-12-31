module

public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C]

/-- The functor `fixedLabelsToAction ρ U` sends a local label object to the identity-section
object over its underlying site object. -/
theorem fixedLabelsToAction_obj {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C)
    (a : FixedLabels H U) :
    (fixedLabelsToAction ρ U).obj a = G.singleObjSection.toFunctor.obj (op a.base.unop.left) := by
  rfl

/-- The action of `fixedLabelsToAction ρ U` on any morphism decomposes into the identity-section
restriction along the underlying arrow followed by the vertical label given by `ρ`. -/
theorem fixedLabelsToAction_map {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C)
    {a b : FixedLabels H U} (h : a ⟶ b) :
    (fixedLabelsToAction ρ U).map h =
      eqToHom (fixedLabelsToAction_obj ρ U a) ≫
        G.singleObjSection.toFunctor.map h.base.unop.left.op ≫
        Stack.singleObjSectionLabel (P := G) (op b.base.unop.left)
          ((ρ.app (op b.base.unop.left)).hom h.fiber) ≫
        eqToHom (fixedLabelsToAction_obj ρ U b).symm := by
  change (Grothendieck.pre (deloopedPresheaf H) (Over.forget U).op ⋙
      Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map h =
    𝟙 _ ≫ G.singleObjSection.toFunctor.map h.base.unop.left.op ≫
      Stack.singleObjSectionLabel (P := G) (op b.base.unop.left)
        ((ρ.app (op b.base.unop.left)).hom h.fiber) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  refine Grothendieck.ext _ _ ?_ ?_
  · change (Over.forget U).op.map h.base = h.base.unop.left.op ≫ 𝟙 _
    exact (Category.comp_id _).symm
  · refine (Category.id_comp _).trans ?_
    have hf : G.singleObjFiber
        ((Grothendieck.pre (deloopedPresheaf H) (Over.forget U).op ⋙
          Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map h) =
        (ρ.app (op b.base.unop.left)).hom h.fiber := by
      refine (Functor.singleObjFiber_map_whiskerRight (F := H) (𝟭 _) ρ
        ((Grothendieck.pre (deloopedPresheaf H) (Over.forget U).op).map h)).trans ?_
      refine congrArg (fun g => (ρ.app (op b.base.unop.left)).hom g) ?_
      exact (Functor.singleObjFiber_pre (F := H) (Over.forget U).op h).trans
        (Functor.singleObjFiber_def ((Over.forget U).op ⋙ H) h)
    have hcomp : G.singleObjFiber
        (G.singleObjSection.toFunctor.map h.base.unop.left.op ≫
          Stack.singleObjSectionLabel (P := G) (op b.base.unop.left)
            ((ρ.app (op b.base.unop.left)).hom h.fiber)) =
        (ρ.app (op b.base.unop.left)).hom h.fiber := by
      refine (G.singleObjFiber_comp _ _).trans ?_
      rw [G.singleObjFiber_def (Stack.singleObjSectionLabel (P := G) _ _),
        G.singleObjFiber_def (G.singleObjSection.toFunctor.map _)]
      change (ρ.app (op b.base.unop.left)).hom h.fiber *
          (G.map (𝟙 (op b.base.unop.left))).hom (G.singleObjSection.map h.base.unop.left.op) = _
      rw [G.singleObjSection_map, map_one, mul_one]
    exact ((G.singleObjFiber_def _).symm.trans (hf.trans hcomp.symm)).trans
      (G.singleObjFiber_def _)

/-- The base of the identity-label object over `U` is `op (Over.mk (𝟙 U))`. -/
theorem fixedLabelIdentity_base (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) :
    (fixedLabelIdentity H U).base = op (Over.mk (𝟙 U)) := by
  rfl

/-- An object included from the fibre over `U` lies over the identity-section object at `op U`. -/
theorem actionFiberInclusion_obj_base {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (U : C) (x : F.obj ⟨op U⟩) :
    ((actionFiberInclusion A U).obj x).base = G.singleObjSection.toFunctor.obj (op U) := by
  obtain ⟨act, rfl⟩ := A
  rfl

/-- A morphism included from the fibre over `U` is vertical over the identity of the base object. -/
theorem actionFiberInclusion_map_base {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (U : C) {x y : F.obj ⟨op U⟩} (f : x ⟶ y) :
    ((actionFiberInclusion A U).map f).base =
      eqToHom ((actionFiberInclusion_obj_base A U x).trans
        (actionFiberInclusion_obj_base A U y).symm) := by
  obtain ⟨act, rfl⟩ := A
  change ((actionFiberInclusion (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act)
      ⟨act, rfl⟩ U).map f).base = 𝟙 _
  exact congrArg Pseudofunctor.Grothendieck.Hom.base (actionFiberInclusion_mk_map act U f)

/-- Pulling back an object in `F` along `f : V ⟶ U` gives a restriction arrow in the total
action category lying over the identity-section arrow of `f.op`. -/
theorem actionFiberInclusion_exists_restrict {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    {V U : C} (f : V ⟶ U) (x : F.obj ⟨op U⟩) :
    ∃ r : (actionFiberInclusion A U).obj x ⟶
        (actionFiberInclusion A V).obj ((F.map f.op.toLoc).toFunctor.obj x),
      r.base = eqToHom (actionFiberInclusion_obj_base A U x) ≫
        G.singleObjSection.toFunctor.map f.op ≫
        eqToHom (actionFiberInclusion_obj_base A V _).symm := by
  obtain ⟨act, rfl⟩ := A
  refine ⟨(⟨G.singleObjSection.toFunctor.map f.op, 𝟙 _⟩ :
      (⟨G.singleObjSection.toFunctor.obj (op U), x⟩ : Pseudofunctor.Grothendieck act) ⟶
        ⟨G.singleObjSection.toFunctor.obj (op V),
          (act.map (G.singleObjSection.toFunctor.map f.op).toLoc).toFunctor.obj x⟩), ?_⟩
  change G.singleObjSection.toFunctor.map f.op =
    𝟙 _ ≫ G.singleObjSection.toFunctor.map f.op ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

end HodgeAtoms
