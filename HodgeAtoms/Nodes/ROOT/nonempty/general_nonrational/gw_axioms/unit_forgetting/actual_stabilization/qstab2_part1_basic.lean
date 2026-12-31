module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "qstab2_part1_basic"]
theorem qstab2Part1Basic
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap n S ξ.obj β)
    (hn : 0 < n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    ∃ (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S))),
      HodgeAtoms.Stack.homologicalDegreeSubstackCondition
        V.scheme V.structureMap (n - 1) S ζ.obj β ∧
      ∃ (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total),
      ∃ (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase),
      ∃ (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map),
      ∃ (hmarks : ∀ i : Fin (n - 1),
        ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
          ζ.obj.of.obj.curve.marking i),
      IsForgottenMarkFiberContraction ξ.obj.of.obj ζ.obj.of.obj ⟨0, hn⟩ ρ hbase := by
  obtain ⟨ζ, ρ, hbase, hmap, hmarks, hfiber⟩ :=
    qstab2Part1BasicGeometry V n S ξ β hβ hn hβn
  have hdegree := qstab2Part1BasicDegree V n S ξ β hβ hn ζ ρ hbase hmap hfiber
  exact ⟨ζ, hdegree, ρ, hbase, hmap, hmarks, hfiber⟩

end HodgeAtoms
