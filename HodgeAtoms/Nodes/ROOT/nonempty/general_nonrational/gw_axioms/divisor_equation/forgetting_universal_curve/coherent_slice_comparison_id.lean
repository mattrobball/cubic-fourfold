module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The identity strong transformation of a slice extension is coherently compared with the
identity strong transformation on the slice pseudofunctor. -/
theorem IsCoherentSliceComparison.id
    {C : Type} [Category C] {B : C} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1}} :
    IsCoherentSliceComparison (rfl : sliceExtension F = sliceExtension F) rfl (𝟙 F)
      (𝟙 (sliceExtension F)) := by
  refine ⟨fun R g => Iso.refl _, fun R R' f g x => ?_⟩
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
    CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct_id_app,
    CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
    CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct_id_naturality_inv,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Cat.Hom₂.comp_app]
  erw [CategoryTheory.Functor.map_id]
  have hobj : (inclFibre (F := F) R' (f ≫ g)).obj ((F.map (Over.homMk f rfl).op.toLoc).toFunctor.obj x) =
      ((sliceExtension F).map f.op.toLoc).toFunctor.obj ((inclFibre (F := F) R g).obj x) :=
    (pullObj_mk (F := F) (w₁ := g) (f₁ := (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)) x).trans rfl
  cases hobj
  erw [CategoryTheory.Functor.map_id]
  simp [CategoryTheory.eqToHom_map, eqToHom_trans, eqToIso.hom]
  exact CategoryTheory.Functor.map_id (inclFibre (F := F) R' (f ≫ g))
    ((F.map (Over.homMk f rfl).op.toLoc).toFunctor.obj x)

end HodgeAtoms.Stack
