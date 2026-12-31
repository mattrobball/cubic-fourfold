module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import TauCeti.AlgebraicGeometry.RationalPoint.Image

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A class represented at some arity has a stable representative at every
arity in its stable range. -/
theorem bigJFixed_change_marks (Y : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d)
    (n : ℕ) (hn : β ≠ 0 ∨ 3 ≤ n) :
    Nonempty ((degreeStableMapProperty Y n β).prop ⟨op (Over.mk (𝟙 (Spec (.of ℂ))))⟩).FullSubcategory := by
  let S := Spec (CommRingCat.of ℂ)
  let U := Over.mk (𝟙 S)
  let : LocallyOfFiniteType U.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : QuasiCompact U.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  let P := fun i => Nonempty ((degreeStableMapProperty Y i β).prop ⟨op U⟩).FullSubcategory
  obtain ⟨r, g, _⟩ := hβ
  have hr : P r := by
    refine ⟨⟨g.toStableMap.obj, degreeStableMapProperty_intro ?_ g.toStableMap.property⟩⟩
    have hc := (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y r).2.1 U β
    apply Eq.mpr (congrFun hc g.toStableMap.obj)
    exact SetLike.coe_injective g.fiber_class
  have hs : β ≠ 0 ∨ 3 ≤ r := by
    by_contra! h
    obtain ⟨e, hlt⟩ := h
    subst β
    exact (degreeZero_unstable_no_complex_family Y r hlt).false hr.some
  have step (i : ℕ) (hi : β ≠ 0 ∨ 3 ≤ i) : P i ↔ P (i+1) := by
    let := degreeStableMapProperty_isClosed Y i β
    let := degreeStableMapProperty_isClosed Y (i+1) β
    let a := actualStabilizationStableRange Y i β hi
    constructor
    · rintro ⟨x⟩
      let C := x.obj.of.obj.curve
      have hne : (Set.univ : Set C.total).Nonempty := by
        obtain ⟨z, _⟩ := (Scheme.Hom.surjective C.toBase) (IsLocalRing.closedPoint ℂ)
        exact ⟨z, trivial⟩
      obtain ⟨z, hz, _⟩ := isOpen_univ.isLocallyClosed.exists_rationalPoint_mem C.toBase hne
      obtain ⟨_, _, _, _, _, _, lift, _⟩ := exists_tautologicalCurve_section Y i β
      obtain ⟨y, _⟩ := lift U (ULiftHom.objUp.{1, 1} x) z hz
      let F := (a.2.val.2.2.1.app ⟨op U⟩).toFunctor
      let : F.IsEquivalence := actualStabilizationStableRange_eFirst_isEquivalence Y i β hi U
      exact ⟨ULiftHom.objDown.{1, 1} (F.asEquivalence.inverse.obj y)⟩
    · rintro ⟨x⟩
      exact ⟨(a.2.val.1.app ⟨op U⟩).toFunctor.obj x⟩
  have span (i j : ℕ) (hi : β ≠ 0 ∨ 3 ≤ i) (h : i ≤ j) : P i ↔ P j := by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact ih.trans (step j (hi.imp_right (fun h => h.trans hij)))
  rcases le_total r n with h|h
  · exact (span r n hs h).mp hr
  · exact (span n r hn h).mpr hr

end HodgeAtoms
