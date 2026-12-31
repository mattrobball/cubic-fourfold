module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.congr_insertions
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.self_map.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.stage_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero

/-!
# The position of the unit in a three-point value of class zero
-/

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

attribute [local instance] Classical.propDecidable

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A represented class in numerical class zero is zero. -/
theorem representedStableMapNumericalFiber_zero (Y : SmoothProjectiveComplexVariety)
    (c : representedStableMapNumericalFiber Y 0) : c.val = (0, 0) := by
  have hc := (mem_representedStableMapNumericalFiber Y 0 c.val).mp c.property
  have h2 : c.val.2 ∈ (representedStableMapHomologyClasses_finite Y 0).toFinset :=
    (Set.Finite.mem_toFinset _).mpr
      ((congrArg (fun t => c.val.2 ∈ representedStableMapHomologyClasses Y.over t) hc.2).mp hc.1)
  rw [fiber_zero Y] at h2
  exact Prod.ext hc.2 (Finset.mem_singleton.mp h2)

/-- The external product of three insertions along one map is the product of their pullbacks. -/
theorem externalCupProduct_three_const {X Z : TopCat.{0}} (g : Z ⟶ X)
    (v : Fin 3 → OrdinaryCohomologyRing X ℂ) :
    externalCupProduct ℂ 3 (fun _ => g) v =
      ordinaryCohomologyPullback ℂ g.hom (v 0) * ordinaryCohomologyPullback ℂ g.hom (v 1) *
        ordinaryCohomologyPullback ℂ g.hom (v 2) := by
  rw [externalCupProduct_eq_def]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  simp [List.ofFn_succ, mul_assoc]

/-- Along one map, moving the unit from the last to the first of three insertions does not change
their external product. -/
theorem externalCupProduct_unit_rotate {X Z : TopCat.{0}} (g : Z ⟶ X)
    (x y : OrdinaryCohomologyRing X ℂ) (v v' : Fin 3 → OrdinaryCohomologyRing X ℂ)
    (h0 : v 0 = x) (h1 : v 1 = y) (h2 : v 2 = 1) (h0' : v' 0 = 1) (h1' : v' 1 = x)
    (h2' : v' 2 = y) :
    externalCupProduct ℂ 3 (fun _ => g) v = externalCupProduct ℂ 3 (fun _ => g) v' := by
  rw [externalCupProduct_three_const, externalCupProduct_three_const,
    h0, h1, h2, h0', h1', h2', map_one, mul_one, one_mul]

/-- On a geometric stage of class zero with three markings the unit may be moved from the last
marking to the first one. -/
theorem finiteBorelDescendantCoefficient_unit_rotate
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (s : ℕ)
    (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y 0) 3 s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ c : representedStableMapNumericalFiber Y 0,
      IsGeometricStableMapBorelStage Y 3 c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c)))
    (x y : OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ)
    (v v' : Fin 3 → OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ)
    (h0 : v 0 = x) (h1 : v 1 = y) (h2 : v 2 = 1) (h0' : v' 0 = 1) (h1' : v' 1 = x)
    (h2' : v' 2 = y) (a : Fin 3 → ℕ) :
    finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) stage v a =
      finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) stage v' a := by
  by_cases hne : Nonempty (representedStableMapNumericalFiber Y 0)
  · obtain ⟨c0⟩ := hne
    have hall (c : representedStableMapNumericalFiber Y 0) : c = c0 :=
      Subtype.ext ((representedStableMapNumericalFiber_zero Y c).trans
        (representedStableMapNumericalFiber_zero Y c0).symm)
    obtain ⟨c, hp, hpr, hev⟩ := stage.exists_self_map_of_reindex (fun _ : PUnit.{1} => c0)
      PUnit.unit 0 ((mark c0).exists_self_map
        (congrArg Prod.snd (representedStableMapNumericalFiber_zero Y c0)) 0)
    refine finiteBorelDescendantCoefficient_eq_of_self_map 0 _ Prod.fst _ _ stage v v' a c hp
      (fun i => ?_) ?_
    · obtain rfl := hall i
      exact hev
    · rw [funext hpr]
      exact externalCupProduct_unit_rotate (stage.pr 0) x y v v' h0 h1 h2 h0' h1' h2'
  · exact finiteBorelDescendantCoefficient_congr 0 _ Prod.fst _ _ stage v v' a
      fun i => (hne ⟨i⟩).elim

/-- In class zero the geometric three-point value with the unit at the last marking is the one with
the unit at the first marking. -/
theorem IsGeometricBorelDescendantValue.unit_rotate
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin 3 → ℕ) (p : Polynomial ℂ)
    (h : IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] a p) :
    IsGeometricBorelDescendantValue Y 3 0 ![1, x, y] a p := by
  refine h.congr_insertions Y 3 0 _ _ a p fun stages mark s => ?_
  exact finiteBorelDescendantCoefficient_unit_rotate Y s (stages s) (mark s) _ _ _ _ rfl rfl
    (borelStageRestriction_one _ s) (borelStageRestriction_one _ s) rfl rfl a

end HodgeAtoms
