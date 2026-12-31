module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.Chow.Pushforward
import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_comp
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fundamental_cycle
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.hyperplane_degree_const
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.proper_pushforward_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.lam_linearity
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.curve_cap_degree_euler

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow

namespace HodgeAtoms.Stack

open CategoryTheory.Limits

/-- If a line has constant Euler degree on the fibres, capping a flat pullback of
a zero-cycle multiplies its degree by that integer. -/
@[blueprint "HodgeAtoms.Stack.fibreCapDegreeOnZeroCycles"]
theorem fibreCapDegreeOnZeroCycles (T : Over (Spec (.of ℂ)))
    [IsProjective T.hom] [IsLocallyNoetherian T.left] {X : Scheme.{0}}
    [IsLocallyNoetherian X] (π : X ⟶ T.left) [PrestableFamily π]
    [PureRelativeDimension 1 π] (N : InvertibleSheaf X) (m : ℤ)
    (hdeg : ∀ (t : Spec (.of ℂ) ⟶ T.left), t ≫ T.hom = 𝟙 _ →
      let : (pullback π t).Over (Spec (.of ℂ)) := ⟨pullback.snd π t⟩
      InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback (pullback.fst π t)).obj N) = m) :
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : X.Over (Spec (.of ℂ)) := ⟨π ≫ T.hom⟩
    letI : IsProper (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper T.hom)
    letI : IsProper (X ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (π ≫ T.hom))
    letI : π.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    ∀ α : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0,
      (properDegreeOfZeroCycles ℂ X).1
        (ChowGroup.chernCap ℂ N.obj (n := 0) (ChowGroup.flatPullback ℂ π 1 α)) =
      m * (properDegreeOfZeroCycles ℂ T.left).1 α := by
  classical
  let : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  let : X.Over (Spec (.of ℂ)) := ⟨π ≫ T.hom⟩
  let : IsProper (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper T.hom)
  let : IsProper (X ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (π ≫ T.hom))
  let : π.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  intro α
  have : CompactSpace T.left := (quasiCompact_iff_compactSpace T.hom).mp inferInstance
  obtain ⟨β, rfl⟩ := cycleClass_surjective α
  obtain ⟨s, hs, he⟩ := cyclesOfDimension_eq_sum_single β
  rw [he, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, mul_smul_comm]
  apply congrArg (fun u : ℤ => β.val y.val • u)
  obtain ⟨t, ht, ht'⟩ := exists_section_of_zero_dim_point T y.val (hs y.val y.property)
  have : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id T.hom t ht
  have cs := closedSubschemeCycle_section_eq_single T t ht y.val (hs y.val y.property) ht'
  have h1 : (properDegreeOfZeroCycles ℂ T.left).1 (cycleClass (closedSubschemeCycle t 0)) = 1 := by
    rw [properDegreeOfZeroCycles_cycleClass]
    erw [cs]
    simpa only [ht'] using cyclesDegree_single_of_section ℂ (X := T.left) (s := t) ht 1
  erw [← cs, h1, mul_one]
  let i := pullback.fst π t
  let : (pullback π t).Over (Spec (.of ℂ)) := ⟨pullback.snd π t⟩
  have : IsProper (pullback π t ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (pullback.snd π t))
  have : IsLocallyNoetherian (pullback π t) := LocallyOfFiniteType.isLocallyNoetherian i
  have : i.IsOver (Spec (.of ℂ)) := ⟨by
    change pullback.fst π t ≫ π ≫ T.hom = pullback.snd π t
    rw [← Category.assoc, pullback.condition, Category.assoc, ht, Category.comp_id]⟩
  have hheight : ∀ z : Spec (.of ℂ), ∃ l : ℕ, Order.height z = l ∧ (l : ℤ) ≤ 0 := by
    intro z
    refine ⟨0, ?_, by simp⟩
    show Order.height z = 0
    rw [Order.height_eq_zero]
    exact fun b _ => (Subsingleton.elim b z).ge
  have hf : ChowGroup.flatPullback ℂ π 1 (cycleClass (closedSubschemeCycle t 0)) =
      ChowGroup.map ℂ i (cycleClass (closedSubschemeCycle (𝟙 (pullback π t)) 1)) := by
    rw [ChowGroup.flatPullback_cycleClass, cyclesFlatPullback_closedSubschemeCycle ℂ π 1 t hheight,
      ChowGroup.map_cycleClass, cyclesMap_eq_cyclesPushforward, ← closedSubschemeCycle_comp]
    simp only [Category.id_comp, Int.natCast_one]
    rfl
  have hd := (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily (pullback.snd π t)).1
  have hc := curveCapDegreeEuler (pullback π t) hd ((InvertibleSheaf.pullback i).obj N)
  erw [hf, properPushforward_chernCap (k := ℂ) i N.obj 0, properDegreeOfZeroCycles_map ℂ i]
  rw [ChowGroup.chernCap_iso ℂ _ _ (eqToIso (InvertibleSheaf.pullback_obj_obj i N).symm) (n := 0)]
  exact hc.trans (hdeg t ht)

end HodgeAtoms.Stack
