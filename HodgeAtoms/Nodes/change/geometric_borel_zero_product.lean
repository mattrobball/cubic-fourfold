module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.congr_insertions
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.self_map.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.stage_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- In class zero the ordered product determines the dependence on insertions,
even when the cotangent powers at the different marks are unequal. -/
@[blueprint "geometric_borel_zero_product"]
theorem IsGeometricBorelDescendantValue.zero_product
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {n : ℕ}
    (v w : Fin (n + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (a : Fin (n + 1) → ℕ) (p : Polynomial ℂ)
    (h : IsGeometricBorelDescendantValue Y (n + 1) 0 v a p)
    (he : (List.ofFn v).prod = (List.ofFn w).prod) :
    IsGeometricBorelDescendantValue Y (n + 1) 0 w a p := by
  classical
  refine h.congr_insertions Y _ 0 v w a p fun stages mark s => ?_
  let Z := ComplexPoint Y.over
  rw [atStage_eq_atStageMap Z s]
  let f := atStageMap Z s
  have hprod (l : List (BorelCohomologyRing Z ℂ)) : (l.map f).prod = f l.prod := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      dsimp only [f]
      rw [← atStage_eq_atStageMap Z s]
      exact (borelStageRestriction_one Z s).symm
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
      dsimp only [f]
      rw [atStageMap_eq_borelStageRestriction]
      exact (borelStageRestriction_mul Z s x l.prod).symm
  let st := stages s
  by_cases hn : Nonempty (representedStableMapNumericalFiber Y 0)
  · obtain ⟨c₀⟩ := hn
    obtain ⟨c, hp, hpr, hev⟩ := st.exists_self_map_of_reindex (fun _ : PUnit.{1} => c₀)
      PUnit.unit 0 ((mark s c₀).exists_self_map
        (congrArg Prod.snd (representedStableMapNumericalFiber_zero Y c₀)) 0)
    refine finiteBorelDescendantCoefficient_eq_of_self_map 0 _ Prod.fst _ _ st _ _ a c hp
      (fun i => ?_) ?_
    · have hi : i = c₀ := Subtype.ext ((representedStableMapNumericalFiber_zero Y i).trans
        (representedStableMapNumericalFiber_zero Y c₀).symm)
      subst i
      exact hev
    · rw [funext hpr]
      have pull (u : Fin (n + 1) → BorelCohomologyRing Z ℂ) :
          externalCupProduct ℂ (n + 1) (fun _ => st.pr 0) (fun i => f (u i)) =
            ordinaryCohomologyPullback ℂ (st.pr 0).hom (f (List.ofFn u).prod) := by
        rw [externalCupProduct_eq_list_prod, ← hprod, map_list_prod, List.map_ofFn,
          List.map_ofFn]
        rfl
      exact (pull v).trans ((congrArg (fun t => ordinaryCohomologyPullback ℂ
        (st.pr 0).hom (f t)) he).trans (pull w).symm)
  · exact finiteBorelDescendantCoefficient_congr 0 _ Prod.fst _ _ st _ _ a
      fun i => (hn ⟨i⟩).elim

end HodgeAtoms
