module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.coherent_slice_comparison

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On objects over any scheme `S`, `stableMapRelabelingMorphism` agrees with
`stableMapMarkingRelabeling`. -/
theorem stableMapRelabelingMorphism_obj
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin m))
    (S : Scheme.{0})
    (x : (stableMapDMRealization Y m β).X.toSchPseudofunctor.obj ⟨op S⟩) :
    ((stableMapRelabelingMorphism Y m β σ).left.app ⟨op S⟩).toFunctor.obj x =
      stableMapMarkingRelabeling Y m β σ x := by
  letI := degreeStableMapProperty_isClosed Y m β
  rw [stableMapRelabelingMorphism]
  erw [StackOver.ofSliceMap_app_obj, markedMapReindexSlice_app]
  all_goals rfl

/-- Over every scheme `S`, `stableMapRelabelingMorphism` induces an equivalence of fibre
groupoids. -/
theorem stableMapRelabelingMorphism_isEquivalence
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin m))
    (S : Scheme.{0}) :
    ((stableMapRelabelingMorphism Y m β σ).left.app ⟨op S⟩).toFunctor.IsEquivalence := by
  letI := degreeStableMapProperty_isClosed Y m β
  have hFib : (stableMapRelabelingMorphism Y m β σ).left.IsFiberwiseEquiv := by
    rw [stableMapRelabelingMorphism]
    exact StackOver.ofSliceMap_isFiberwiseEquiv
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
      (markedMapReindexSlice Y.structureMap m (degreeStableMapProperty Y m β) σ
        (fun T η hη => degreeStableMapProperty_reindex Y m β (T := T) η σ hη))
      (fun U => markedMapReindexSlice_isEquivalence Y.structureMap m
        (degreeStableMapProperty Y m β) σ
        (fun T η hη => degreeStableMapProperty_reindex Y m β (T := T) η σ hη)
        (fun T η hη => degreeStableMapProperty_reindex Y m β (T := T) η σ.symm hη) U)
  exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hFib S

/-- `stableMapRelabelingMorphism` agrees coherently with `markedMapReindexSlice` on all slice
fibres and under pullbacks. -/
theorem stableMapRelabelingMorphism_isCoherentSliceComparison
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin m)) :
    letI := degreeStableMapProperty_isClosed Y m β
    IsCoherentSliceComparison
      (degreeForgetfulMorphism_realization Y m β)
      (degreeForgetfulMorphism_realization Y m β)
      (markedMapReindexSlice Y.structureMap m (degreeStableMapProperty Y m β) σ
        (fun T η hη => degreeStableMapProperty_reindex Y m β (T := T) η σ hη))
      (stableMapRelabelingMorphism Y m β σ).left := by
  letI := degreeStableMapProperty_isClosed Y m β
  exact StackOver.ofSliceMap_sliceComparison
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
    (markedMapReindexSlice Y.structureMap m (degreeStableMapProperty Y m β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y m β (T := T) η σ hη))

/-- When `σ` is the identity permutation, `stableMapRelabelingMorphism` is coherently isomorphic
to the identity strong transformation on `stableMapDMRealization Y m β`. -/
theorem stableMapRelabelingMorphism_iso_id
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin m))
    (hσ : σ = Equiv.refl (Fin m)) :
    let M := stableMapDMRealization Y m β
    let rStrong : M.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor :=
      (stableMapRelabelingMorphism Y m β σ).left
    Nonempty (rStrong ≅ Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) := by
  letI := degreeStableMapProperty_isClosed Y m β
  let hG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β
  let hS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β
  let α := markedMapReindexSlice Y.structureMap m (degreeStableMapProperty Y m β) σ
    (fun T η hη => degreeStableMapProperty_reindex Y m β (T := T) η σ hη)
  have h1 := StackOver.ofSliceMap_iso_of_iso hG hG hS hS
    (markedMapReindexSlice_iso_id Y.structureMap m (degreeStableMapProperty Y m β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y m β (T := T) η σ hη) hσ)
  have h2 := StackOver.ofSliceMap_id_iso hG hS
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := h2
  exact ⟨e1 ≪≫ e2⟩

end HodgeAtoms.Stack
