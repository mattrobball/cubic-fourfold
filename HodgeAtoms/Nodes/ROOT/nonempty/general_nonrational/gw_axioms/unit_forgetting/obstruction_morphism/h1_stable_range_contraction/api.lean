module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On every family in the stable range, the chosen contraction for forgetting the
first marking preserves the targets, carries the shifted markings to the target
markings, satisfies the extra-mark fiber description and is a forgotten-mark
fiber contraction. -/
theorem forgettingStableRangeContraction
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (S : Over (Spec (.of ℂ))) (η : Mn1.obj ⟨op S⟩),
      let F := η.obj.of.obj
      let G := ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
      let r := d.2.2.2 S η
      ∃ (hbase : r ≫ G.curve.toBase = F.curve.toBase),
        r ≫ G.map = F.map ∧
        (∀ j : Fin n, F.curve.marking j.succ ≫ r = G.curve.marking j) ∧
        extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) r hbase
          (F.curve.marking 0 ≫ r) (by rw [Category.assoc, hbase, F.curve.marking_comp_toBase]) ∧
        IsForgottenMarkFiberContraction F G 0 r hbase := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n + 1) β
  intro Mn1 d
  have spec : (actualStabilizationStableRange Y n β hStable).1 d :=
    (actualStabilizationStableRange Y n β hStable).2.property
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, family⟩ := spec
  intro S η
  obtain ⟨hbase, hmap, hmarks, hdesc⟩ := family S η
  let ξ := (d.1.app ⟨op S⟩).toFunctor.obj η
  refine ⟨hbase, hmap, hmarks, hdesc, ?_⟩
  exact isForgottenMarkFiberContraction_of_extraMarkFiberDescription
    η.obj.of.obj ξ.obj.of.obj
    η.obj.of.property ξ.obj.of.property
    (degreeStableMapProperty_stable ξ.property)
    (d.2.2.2 S η) hbase
    (η.obj.of.obj.curve.marking 0 ≫ d.2.2.2 S η)
    (by rw [Category.assoc, hbase, η.obj.of.obj.curve.marking_comp_toBase])
    hdesc

end HodgeAtoms.Stack
