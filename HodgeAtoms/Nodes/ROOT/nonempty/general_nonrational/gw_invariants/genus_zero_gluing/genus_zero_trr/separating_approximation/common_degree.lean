module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.fine_frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

open HodgeAtoms.HilbertGraph
local notation "CSch" => Over S₀

/-- For any fixed embedding, all stable maps of the given homology class have a common numerical degree satisfying the stable range, including when all test bases are empty. -/
theorem stableMap_commonPolarizationDegree (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : H₂(Y)) (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [AlgebraicGeometry.IsClosedImmersion j.left] :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    letI := degreeStableMapProperty_isClosed Y n β
    let K := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ d : ℕ, 3 ≤ 3 * d + n ∧ ∀ (S : CSch) (x : K.obj ⟨op S⟩),
      (stableMapPolarizationDegreeProperty Y.over H n (d : ℤ)).prop ⟨op S⟩
        ⟨x.obj, (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2⟩ := by
  intro H K
  let := ComplexPoint.secondCountableTopology Y.over
  let Ttop := TopCat.of (ComplexPoint Y.over)
  let d : ℤ := ((Ttop.singularKronecker ℤ 2
    ((cochainModelComparison ℤ Ttop 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
  have hn : ∀ (S : CSch) (x : K.obj ⟨op S⟩),
      (stableMapPolarizationDegreeProperty Y.over H n d).prop ⟨op S⟩
        ⟨x.obj, (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2⟩ :=
    homologicalDegreeComponent_numerical.{0} Y n β N j
  by_cases h : 0 ≤ d ∧ 3 ≤ 3 * d + (n : ℤ)
  · refine ⟨d.toNat, by have := h.2; omega, ?_⟩
    rw [Int.toNat_of_nonneg h.1]
    exact hn
  · refine ⟨1, by omega, ?_⟩
    intro S x L _ _ s
    have hstable : PrestableMap.IsStableMap x.obj.of.obj :=
      stableMapObjectProperty_prop_iff.mp
        (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2
    obtain ⟨h₀,h₁⟩ := (boundedPolarizationEmbedding n d Y N j S ⟨x.obj,hstable⟩
      (fun K _ _ a => hn S x K a)).1 ⟨s (Classical.arbitrary _)⟩
    have he : 1 ≤ 3 * d + (n : ℤ) - 2 := h₁
    exact (h ⟨h₀, by omega⟩).elim

end HodgeAtoms.Stack
