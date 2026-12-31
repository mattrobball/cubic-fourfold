module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.represented_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A complex point of the glued degree stack puts the ordered tuple's homology sum
in the numerical fibre of the pushed centre plus the occupied arms. -/
theorem bigJFixed_tuple_degree (F Y : SmoothProjectiveComplexVariety)
    (f : F.over ⟶ Y.over) [IsClosedImmersion f.left] {n : ℕ}
    (e : effectiveNumericalCurveClasses F.structureMap)
    (d : Fin n → effectiveNumericalCurveClasses Y.structureMap)
    (b : ↥(representedStableMapNumericalFiber F e))
    (a : ∀ j, ↥(representedStableMapNumericalFiber Y (d j))) :
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      f (fun _ => 𝟙 Y.over)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        b.val.2 (fun j => (a j).val.2)
    let ds := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (inc i)) (δ i)
    let point := Over.mk (𝟙 (Spec (.of ℂ)))
    ∀ (m : ℕ) (_ : ((degreeStableMapProperty Y m (∑ i, ds i)).prop ⟨op point⟩).FullSubcategory),
      (∑ i, ds i) ∈ representedStableMapHomologyClasses Y.over
        (numericalInclusionPushforward f.left (Over.w f) e + ∑ j, d j) := by
  intro W inc δ ds point m x
  let D : Fin (n+1) → effectiveNumericalCurveClasses Y.structureMap :=
    Fin.cons (α := fun _ => effectiveNumericalCurveClasses Y.structureMap)
      (numericalInclusionPushforward f.left (Over.w f) e) d
  have hd : ∀ i, ds i ∈ representedStableMapHomologyClasses Y.over (D i) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      obtain ⟨hb, he⟩ := (mem_representedStableMapNumericalFiber F e _).mp b.property
      rw [he] at hb
      exact representedStableMapHomologyClasses_inclusion Y F f e b.val.2 hb
    | succ j =>
      obtain ⟨ha, he⟩ := (mem_representedStableMapNumericalFiber Y (d j) _).mp (a j).property
      rw [he] at ha
      change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (𝟙 Y.over))
        (a j).val.2 ∈ representedStableMapHomologyClasses Y.over (d j)
      rw [complexAnalytification.map_id, IntegralKronecker.integralHomologyMap_id]
      exact ha
  have eq : (∑ i, D i) = numericalInclusionPushforward f.left (Over.w f) e + ∑ j, d j := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [← eq]
  have : LocallyOfFiniteType point.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  have : QuasiCompact point.hom := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  have hComparison := (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y m).2.1 point (∑ i, ds i)
  have hDegree : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap m point x.obj (∑ i, ds i) = ⊤ :=
    Eq.mp (congrFun hComparison x.obj) x.property.1
  exact bigJFixed_represented_sum Y D ds hd m
    ⟨⟨x.obj, x.property.2⟩, congrArg (fun U : point.left.Opens => (U : Set point.left)) hDegree⟩

end HodgeAtoms
