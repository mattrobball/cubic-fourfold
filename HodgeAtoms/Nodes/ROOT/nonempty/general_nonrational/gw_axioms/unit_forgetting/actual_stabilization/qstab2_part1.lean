module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The relative stabilization after forgetting the first marking of a stable map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1"]
theorem qstab2Part1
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
      IsForgottenMarkFiberContraction ξ.obj.of.obj ζ.obj.of.obj ⟨0, hn⟩ ρ hbase ∧
      (∀ (ζ' : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
        (LocallyDiscrete.mk (op S)))
        (_hβ' : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
          V.scheme V.structureMap (n - 1) S ζ'.obj β)
        (ρ' : ξ.obj.of.obj.curve.total ⟶ ζ'.obj.of.obj.curve.total)
        (hbase' : ρ' ≫ ζ'.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase),
        (ρ' ≫ ζ'.obj.of.obj.map = ξ.obj.of.obj.map) →
        (∀ i : Fin (n - 1),
          ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ' =
            ζ'.obj.of.obj.curve.marking i) →
        IsForgottenMarkFiberContraction ξ.obj.of.obj ζ'.obj.of.obj ⟨0, hn⟩ ρ' hbase' →
        ∃! e : ζ ≅ ζ', ρ ≫ e.hom.hom.iso.hom.hom.curve.hom = ρ') ∧
      (∀ (T : Over (Spec (.of ℂ))) (a : T ⟶ S),
        let ξT := ((HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).map
          a.op.toLoc).toFunctor.obj ξ
        let ζT := ((HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).map
          a.op.toLoc).toFunctor.obj ζ
        let r : ξT.obj.of.obj.curve.total ⟶ ζT.obj.of.obj.curve.total :=
          Limits.pullback.map ξ.obj.of.obj.curve.toBase a.left
            ζ.obj.of.obj.curve.toBase a.left ρ (𝟙 _) (𝟙 _)
            (by simpa using hbase.symm) (by simp)
        HodgeAtoms.Stack.homologicalDegreeSubstackCondition
          V.scheme V.structureMap (n - 1) T ζT.obj β ∧
        ∃ (hrbase : r ≫ ζT.obj.of.obj.curve.toBase = ξT.obj.of.obj.curve.toBase),
          r ≫ ζT.obj.of.obj.map = ξT.obj.of.obj.map ∧
          (∀ i : Fin (n - 1),
            ξT.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ r =
              ζT.obj.of.obj.curve.marking i) ∧
          IsForgottenMarkFiberContraction ξT.obj.of.obj ζT.obj.of.obj ⟨0, hn⟩ r hrbase) ∧
      (∀ (ξ' : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
            (LocallyDiscrete.mk (op S)))
          (_hξ' : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
            V.scheme V.structureMap n S ξ'.obj β)
          (φ : ξ ⟶ ξ')
          (ζ' : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
            (LocallyDiscrete.mk (op S)))
          (_hζ' : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
            V.scheme V.structureMap (n - 1) S ζ'.obj β)
          (ρ' : ξ'.obj.of.obj.curve.total ⟶ ζ'.obj.of.obj.curve.total)
          (hbase' : ρ' ≫ ζ'.obj.of.obj.curve.toBase = ξ'.obj.of.obj.curve.toBase),
          (ρ' ≫ ζ'.obj.of.obj.map = ξ'.obj.of.obj.map) →
          (∀ i : Fin (n - 1),
            ξ'.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ' =
              ζ'.obj.of.obj.curve.marking i) →
          IsForgottenMarkFiberContraction ξ'.obj.of.obj ζ'.obj.of.obj ⟨0, hn⟩ ρ' hbase' →
          ∃! e : ζ ≅ ζ',
            ρ ≫ e.hom.hom.iso.hom.hom.curve.hom =
              φ.hom.iso.hom.hom.curve.hom ≫ ρ') := by
  obtain ⟨ζ, hζ, ρ, hbase, hmap, hmarks, hfiber⟩ :=
    qstab2Part1Basic V n S ξ β hβ hn hβn
  exact ⟨ζ, hζ, ρ, hbase, hmap, hmarks, hfiber,
    qstab2Part1Compat V n S ξ β hn ζ hζ ρ hbase hmap hmarks hfiber⟩

end HodgeAtoms
