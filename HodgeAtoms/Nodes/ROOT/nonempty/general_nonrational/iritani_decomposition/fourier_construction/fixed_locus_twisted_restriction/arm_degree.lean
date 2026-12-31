module
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_recover_degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A common pointed arm determines its numerical label as well as its
represented homology class, even across different numerical fibres. -/
theorem bigJFixed_arm_degree (Y : SmoothProjectiveComplexVariety)
    {d e : effectiveNumericalCurveClasses Y.over.hom}
    (a : ↥(representedStableMapNumericalFiber Y d))
    (b : ↥(representedStableMapNumericalFiber Y e))
    {n : ℕ} {A B : MarkedMapObject Y.over.hom (𝟙 S) n}
    (ha : (degreeStableMapProperty Y n a.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ A)
    (hb : (degreeStableMapProperty Y n b.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ B)
    (p : A ≅ B) : d = e ∧ a.val.2 = b.val.2 := by
  let P := Over.mk (𝟙 S)
  let : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : IsGrothendieckProjective Y.structureMap :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have eq : a.val.2 = b.val.2 :=
    (degreeStableMapProperty_fibreDegree Y (𝟙 P) A ha).symm.trans
      ((markedMapFibreDegree_eq_of_iso _ _ _ ((markedMapPull Y.structureMap n (𝟙 P)).mapIso p)).trans
        (degreeStableMapProperty_fibreDegree Y (𝟙 P) B hb))
  let F : GenusZeroStableMap Y.over n a.val.2 P :=
    ⟨⟨A, degreeStableMapProperty_stable ha⟩,
      markedMapDegreeLocus_eq_univ_of_prop Y.scheme Y.structureMap n P A a.val.2
        (degreeStableMapProperty_degree ha)⟩
  obtain ⟨h,hd⟩ := (mem_representedStableMapNumericalFiber Y d _).mp a.property
  obtain ⟨h',he⟩ := (mem_representedStableMapNumericalFiber Y e _).mp b.property
  refine ⟨hd.symm.trans (Eq.trans ?_ he),eq⟩
  exact Subtype.ext ((quotient_mk_markedMapPointImageCycle_eq Y _ F h).symm.trans
    (quotient_mk_markedMapPointImageCycle_eq Y _ F (eq.symm ▸ h')))
end HodgeAtoms
