module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.inclusion.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_slice_ff
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

theorem markedFamilyFactor_iff {S B Y : Scheme.{0}} {p : Y ⟶ B} {q : Y ⟶ S}
    {n : ℕ} (m : Fin n)
    (P D : (markedMapSlicePseudofunctor q n).ObjectProperty)
    [P.IsClosedUnderMapObj] [D.IsClosedUnderMapObj]
    (R : (markedMapSlicePseudofunctor p n).ObjectProperty) [R.IsClosedUnderMapObj]
    (hd : ∀ {T x}, D.prop T x → P.prop T x)
    (hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((markedMapSlicePseudofunctor q n).obj ⟨U⟩))
    (v : sliceExtension R.fullsubcategory ⟶ sliceExtension P.fullsubcategory)
    (hv : MarkedFamilyComparison P R v (𝟙 _) (𝟙 Y))
    (Φ : sliceExtension D.fullsubcategory ⟶ sliceExtension R.fullsubcategory) :
    Nonempty (sliceExtensionMap D.ι ≅ (Φ ≫ v) ≫ sliceExtensionMap P.ι) ↔
      MarkedFamilyComparison R D Φ (𝟙 _) (𝟙 Y) := by
  obtain ⟨a,ha,⟨ea⟩⟩ := markedFamilyInclusion D P hd hg
  have hf := sliceExtensionMap_fullyFaithful P.ι hg (fun U =>
    ⟨inferInstanceAs (P.prop ⟨op U⟩).ι.Full, inferInstanceAs (P.prop ⟨op U⟩).ι.Faithful⟩)
  have hv' : MarkedFamilyComparison P R (Φ ≫ v) Φ (𝟙 Y) :=
    (hv.precomp Φ).comp ((MarkedFamilyComparison.iso_iff R m _ _).mpr ⟨ρ_ Φ⟩) (Category.id_comp _)
  constructor
  · rintro ⟨e⟩
    obtain ⟨i,_⟩ := exists_whiskerRightIso_eq_of_fullyFaithful
      (l := sliceExtensionMap P.ι) (η := Φ ≫ v) (θ := a)
      (fun T => (hf T.as.unop).1) (fun T => (hf T.as.unop).2) (e.symm ≪≫ ea.symm)
    have hi := (MarkedFamilyComparison.iso_iff P m _ _).mpr ⟨i⟩
    exact hv'.cancel (hi.comp ha (Category.id_comp _)) (Category.id_comp _)
  · intro h
    have hrev : MarkedFamilyComparison D P (𝟙 _) a (𝟙 Y) :=
      ha.cancel ((MarkedFamilyComparison.iso_iff P m a a).mpr ⟨Iso.refl _⟩) (Category.id_comp _)
    obtain ⟨e⟩ := (MarkedFamilyComparison.iso_iff P m (Φ ≫ v) a).mp
      ((hv'.comp h (Category.id_comp _)).comp hrev (Category.id_comp _))
    exact ⟨ea.symm ≪≫ whiskerRightIso e.symm _⟩

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed

/-- A vertical form is exactly a comparison preserving the curve and the map to the target. -/
@[blueprint "HodgeAtoms.Stack.verticalForm_iff_comparison"]
theorem verticalForm_iff_comparison (V : SmoothProjectiveComplexVariety)
    {B : Scheme.{0}} (p : V.scheme ⟶ B) (b : B ⟶ Spec (CommRingCat.of ℂ))
    (h : p ≫ b = V.structureMap) (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (Φ : sliceExtension (degreeStableMapProperty V n β).fullsubcategory ⟶
      sliceExtension ((stableMapObjectProperty p n).fullsubcategory)) :
    IsVerticalForm V p b h n m β Φ ↔
      MarkedFamilyComparison (stableMapObjectProperty p n) (degreeStableMapProperty V n β)
        Φ (𝟙 _) (𝟙 _) := by
  have e := markedFamilyFactor_iff m (stableMapObjectProperty V.structureMap n)
    (degreeStableMapProperty V n β) (stableMapObjectProperty p n)
    (fun hx => degreeStableMapProperty_stable hx)
    (fun U => by constructor; intro x y f; exact (Core.isoMk f.iso).isIso_hom)
    (verticalInclusion p b V.structureMap h n m)
    (verticalInclusion_comparison p b V.structureMap h n m).2 Φ
  refine Iff.trans ?_ e
  exact ⟨IsVerticalForm.iso, IsVerticalForm.mk⟩

end HodgeAtoms.Stack
