module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.cancel.api
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms

/-- The comparison of total categories commutes strictly with slice maps. -/
theorem mixedSwap_total {B : Scheme.{0}}
    {F G : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}} (R : F ⟶ G) :
    map (sliceExtensionMap R) ⋙ sliceExtensionTotalComparison G =
      sliceExtensionTotalComparison F ⋙ map R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  have h := (sliceMapE R).hom.naturality f
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at h
  erw [Category.comp_id, Category.id_comp] at h
  exact eq_of_heq ((heq_of_eq h).trans ((eqToHom_comp_heq _ _).trans
    (comp_eqToHom_heq _ _)).symm)

/-- The map of total curves underlying a family arrow is unchanged by permuting labels. -/
theorem markedMapTotalCurveMap_reindex_fiber
    {B Y : Scheme.{0}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (R : P.fullsubcategory ⟶ P.fullsubcategory)
    (hmap : ∀ i {x y : P.fullsubcategory.obj i} (g : x ⟶ y),
      HEq ((R.app i).toFunctor.map g).hom.iso.hom.hom.curve.hom g.hom.iso.hom.hom.curve.hom)
    (hn : ∀ {i j} (f : i ⟶ j) (x : P.fullsubcategory.obj i),
      let y := (R.app j).toFunctor.obj ((P.fullsubcategory.map f).toFunctor.obj x)
      y = (P.fullsubcategory.map f).toFunctor.obj ((R.app i).toFunctor.obj x) ∧
      HEq ((R.naturality f).hom.toNatTrans.app x) (𝟙 y))
    {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y) :
    HEq (((map R).map f).fiber.hom.iso.hom.hom.curve.hom)
      f.fiber.hom.iso.hom.hom.curve.hom := by
  obtain ⟨e, he⟩ := hn f.base.op.toLoc y.fiber
  have h := hmap ⟨op x.base⟩ f.fiber
  have hid : ∀ {X Y Z : P.fullsubcategory.obj ⟨op x.base⟩} (u : X ⟶ Y) (v : Y ⟶ Z),
      Y = Z → HEq v (𝟙 Y) → HEq (u ≫ v) u := by
    rintro X Y _ u v rfl hv
    rw [eq_of_heq hv, Category.comp_id]
  have hf := hid ((R.app ⟨op x.base⟩).toFunctor.map f.fiber) _ e he
  have hcurve : ∀ {X Y Z : P.fullsubcategory.obj ⟨op x.base⟩} (u : X ⟶ Y) (v : X ⟶ Z),
      Y = Z → HEq v u → HEq v.hom.iso.hom.hom.curve.hom u.hom.iso.hom.hom.curve.hom := by
    rintro X Y _ u v rfl hv
    rw [eq_of_heq hv]
  exact (hcurve _ _ e hf).trans h

/-- The map of total curves underlying a family arrow is unchanged by permuting labels. -/
theorem markedMapTotalCurveMap_reindex
    {B Y : Scheme.{0}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y) :
    HEq (markedMapTotalCurveMap P ((map (markedMapReindexSlice sY m P σ hP)).map f))
      (markedMapTotalCurveMap P f) := by
  let R := markedMapReindexSlice sY m P σ hP
  have hmap : ∀ i {a b : P.fullsubcategory.obj i} (g : a ⟶ b),
      HEq ((R.app i).toFunctor.map g).hom.iso.hom.hom.curve.hom g.hom.iso.hom.hom.curve.hom := by
    intro i a b g
    unfold R
    rw [markedMapReindexSlice_app]
    exact heq_of_eq (markedMapReindexSliceApp_map_curve_hom sY m P σ hP i g)
  have hh := markedMapTotalCurveMap_reindex_fiber sY m P R hmap
    (fun f x => markedMapReindexSlice_nat_heq sY m P σ hP f x) f
  apply heq_of_eq
  exact congrArg (fun k => k ≫ Limits.pullback.fst y.fiber.obj.of.obj.curve.toBase f.base.left)
    (eq_of_heq hh)

end HodgeAtoms
