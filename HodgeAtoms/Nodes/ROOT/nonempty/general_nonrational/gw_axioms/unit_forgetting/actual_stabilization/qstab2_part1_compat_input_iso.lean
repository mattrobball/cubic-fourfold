module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "qstab2_part1_compat_input_iso"]
theorem qstab2Part1CompatInputIso
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hn : 0 < n)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (hζ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap (n - 1) S ζ.obj β)
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (hmarks : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
        ζ.obj.of.obj.curve.marking i)
    (hfiber : IsForgottenMarkFiberContraction ξ.obj.of.obj ζ.obj.of.obj ⟨0, hn⟩ ρ hbase) :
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
  intro ξ' _hξ' φ ζ' _hζ' ρ' hbase' hmap' hmarks' hfiber'
  set φtot : ξ.obj.of.obj.curve.total ⟶ ξ'.obj.of.obj.curve.total :=
    φ.hom.iso.hom.hom.curve.hom with hφtotdef
  have hbaseφ : φtot ≫ ξ'.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase :=
    φ.hom.iso.hom.hom.curve.hom_comp_toBase
  have hmapφ : φtot ≫ ξ'.obj.of.obj.map = ξ.obj.of.obj.map :=
    φ.hom.iso.hom.hom.hom_comp_map
  have hmarkφ : ∀ i : Fin n,
      ξ.obj.of.obj.curve.marking i ≫ φtot = ξ'.obj.of.obj.curve.marking i :=
    fun i ↦ φ.hom.iso.hom.hom.curve.marking_comp_hom i
  haveI : IsIso φtot := inferInstance
  have hbase'' : (φtot ≫ ρ') ≫ ζ'.obj.of.obj.curve.toBase =
      ξ.obj.of.obj.curve.toBase := by
    rw [Category.assoc, hbase', hbaseφ]
  have hmap'' : (φtot ≫ ρ') ≫ ζ'.obj.of.obj.map = ξ.obj.of.obj.map := by
    rw [Category.assoc, hmap', hmapφ]
  have hmarks'' : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ (φtot ≫ ρ') =
        ζ'.obj.of.obj.curve.marking i := by
    intro i
    rw [← Category.assoc, hmarkφ, hmarks' i]
  have hfiber'' : IsForgottenMarkFiberContraction ξ.obj.of.obj ζ'.obj.of.obj ⟨0, hn⟩
      (φtot ≫ ρ') hbase'' :=
    isForgottenMarkFiberContraction_precomp_iso ⟨0, hn⟩ φtot hbaseφ hmarkφ hmapφ hfiber'
  exact qstab2Part1CompatUniqueness V n S ξ β hn ζ hζ ρ hbase hmap hmarks hfiber
    ζ' _hζ' (φtot ≫ ρ') hbase'' hmap'' hmarks'' hfiber''

end HodgeAtoms
