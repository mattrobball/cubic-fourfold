module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Inclusion between two full subcategories of maps preserves the universal marked family. -/
@[blueprint "HodgeAtoms.Stack.markedFamilyInclusion"]
theorem markedFamilyInclusion {n : ℕ} {B Y : Scheme.{0}} {p : Y ⟶ B}
    (P Q : (markedMapSlicePseudofunctor p n).ObjectProperty)
    [P.IsClosedUnderMapObj] [Q.IsClosedUnderMapObj]
    (h : ∀ {T x}, P.prop T x → Q.prop T x)
    (hg : ∀ U : (Over B)ᵒᵖ, IsGroupoid ((markedMapSlicePseudofunctor p n).obj ⟨U⟩)) :
    ∃ a : sliceExtension P.fullsubcategory ⟶ sliceExtension Q.fullsubcategory,
      MarkedFamilyComparison Q P a (𝟙 _) (𝟙 Y) ∧
      Nonempty (a ≫ sliceExtensionMap Q.ι ≅ sliceExtensionMap P.ι) := by
  let r := P.restrictStrongTrans Q (𝟙 _) (fun h₁ => h h₁)
  refine ⟨sliceExtensionMap r, ?_, ?_⟩
  · constructor
    dsimp only
    rw [CoGrothendieck.map_id_eq]
    refine ⟨fun x => Iso.refl _, ?_, ?_⟩
    · intro x y f
      rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp,
        Functor.comp_map, sliceMap_totalComparison_map]
      let k := (sliceExtensionTotalComparison P.fullsubcategory).map f
      have he : ((CoGrothendieck.map r).map k).fiber.hom = k.fiber.hom := by
        change k.fiber.hom ≫ (𝟙 _ ≫ 𝟙 _) = _
        rw [Category.id_comp, Category.comp_id]
      unfold markedMapTotalCurveMap
      rw [he]
      rfl
    · intro x
      refine ⟨rfl, ?_, fun i => ?_, ?_⟩
      all_goals simp only [Iso.refl_hom, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  · have e : r ≫ Q.ι ≅ P.ι := by
      refine Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) ?_
      intro x y f
      apply Cat.Hom₂.ext
      ext a
      change 𝟙 _ ≫ 𝟙 _ = _ ≫ _
      rw [Cat.whiskerRight_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      change 𝟙 _ ≫ 𝟙 _ = ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫
        ((markedMapSlicePseudofunctor p n).map f).toFunctor.map (𝟙 _)
      simp only [Category.id_comp]
      exact (((markedMapSlicePseudofunctor p n).map f).toFunctor.map_id _).symm
    exact ⟨sliceExtensionMap_comp_iso hg r Q.ι ≪≫ sliceExtensionMapIso e⟩

end HodgeAtoms.Stack
