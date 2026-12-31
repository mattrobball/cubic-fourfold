module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change

public section
open CategoryTheory Opposite AlgebraicGeometry
namespace HodgeAtoms

/-- **Classes of stable maps.** If the stack of stable maps with `n` marks and class `β` has a point, then `β` is
effective, and `β` is not zero unless there are three marks. -/
theorem effective_and_stable_of_points (Y : SmoothProjectiveComplexVariety) {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (h : Nonempty (Stack.StackPoints (Stack.stableMapDMRealization Y n β).X)) :
    β ∈ projectiveEffectiveCurveHomology Y.over ∧ (β ≠ 0 ∨ 3 ≤ n) := by
  let point := Over.mk (𝟙 (Spec (.of ℂ)))
  let : LocallyOfFiniteType point.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let : QuasiCompact point.hom := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  have hn : ¬ IsEmpty ((Stack.degreeStableMapProperty Y n β).prop ⟨op point⟩).FullSubcategory := fun hE =>
    (not_isEmpty_iff.mpr h) (stableMap_points_empty_of_no_complex_family Y n β hE)
  constructor
  · obtain ⟨x⟩ := not_isEmpty_iff.mp hn
    have hC := (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.1 point β
    have hD : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n point x.obj β = ⊤ :=
      Eq.mp (congrFun hC x.obj) x.property.1
    let family : (Stack.stableMapSlicePseudofunctor Y.structureMap n).obj ⟨op point⟩ :=
      ⟨x.obj, x.property.2⟩
    exact stableMap_mem_projectiveEffectiveCurveHomology Y
      ⟨family, congrArg (fun U : point.left.Opens => (U : Set point.left)) hD⟩
  · by_contra hne
    push Not at hne
    obtain ⟨rfl, hlt⟩ := hne
    exact hn (degreeZero_unstable_no_complex_family Y n hlt)

end HodgeAtoms
