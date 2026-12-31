module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_gluing
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A genus-zero stable map of class `β` over a locally finite type complex scheme with a complex
point restricts to a genus-zero stable map of class `β` over `Spec ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.stable_map_restrict_complex_point"]
theorem stableMapRestrictComplexPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] (_x : ComplexPoint S)
    (_F : Stack.GenusZeroStableMap Y.over n β S) :
    letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    Nonempty (Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 (Spec (.of ℂ))))) := by
  let hPtFT : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  have hPtQC : QuasiCompact (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  have : IsIntegral Y.scheme := Y.isIntegral
  have : Smooth Y.structureMap := Y.smooth
  have : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have : ConnectedSpace Y.scheme := inferInstance
  let pt : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  -- Over the point, the degree locus is everything once every fiber class is `β`.
  have h_point : ∀ η : (Stack.markedMapSlicePseudofunctor Y.over.hom n).obj
      (LocallyDiscrete.mk (Opposite.op pt)),
      (∀ s : ComplexPoint pt, complexFiberClass Y.over pt n η s = β) →
      Stack.markedMapDegreeLocus Y.over.left Y.over.hom n pt hPtFT η β = Set.univ := by
    intro η hη
    obtain ⟨loci, -, -, -, hLoc, -⟩ :=
      arbitraryBaseDescentGlues Y.scheme Y.structureMap n pt η
    have h_comp := arbitraryBaseDescentComparisons Y.scheme Y.structureMap n pt η loci hLoc
    have h_top : loci β = ⊤ := (h_comp.2.2.1 β).mpr hη
    have h_eq : loci β = finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n pt η β :=
      h_comp.2.1 β
    have h_set : (finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n pt η β :
        Set pt.left) = Set.univ := by
      rw [← h_eq, h_top, TopologicalSpace.Opens.coe_top]
    have h_carrier : (finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n pt η β :
        Set pt.left) = Stack.markedMapDegreeLocus Y.scheme Y.structureMap n pt hPtFT η β := rfl
    rw [h_carrier] at h_set
    exact h_set
  -- Pull the stable family back along the complex point.
  let P := Stack.stableMapSlicePseudofunctor Y.over.hom n
  let η : P.obj (LocallyDiscrete.mk (Opposite.op pt)) :=
    ((P.map _x.op.toLoc).toFunctor.obj _F.toStableMap)
  refine ⟨{ toStableMap := η, fiber_class := h_point η.obj ?_ }⟩
  intro s
  have h_pull : complexFiberClass Y.over pt n η.obj s =
      complexFiberClass Y.over S n _F.toStableMap.obj (s ≫ _x) :=
    complexFiberClass_pullback Y.over S pt n _x _F.toStableMap.obj s
  rw [h_pull]
  apply complexFiberClass_eq_of_mem_markedMapDegreeLocus
  rw [_F.fiber_class]
  exact Set.mem_univ _

end HodgeAtoms
