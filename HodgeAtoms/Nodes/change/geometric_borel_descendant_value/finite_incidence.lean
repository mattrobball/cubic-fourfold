module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.congr_insertions
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_linearity
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_chow_support
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.external_cup_slide
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.linear.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A finite-stage descendant vanishes when one insertion restricts to zero on the
marked evaluation support in each represented class. -/
theorem finiteBorelDescendantCoefficient_vanish_on_support
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (s : ℕ)
    (st : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ c : representedStableMapNumericalFiber Y d, IsGeometricStableMapBorelStage Y n
        c.val.2 s (st.reindex (fun _ : PUnit.{1} => c)))
    (L : Set (borelApproximation (ComplexPoint Y.over) s)) (i : Fin n)
    (hL : ∀ β ∈ representedStableMapHomologyClasses Y.over d,
          ∀ stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
            (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
          IsGeometricStableMapBorelStage Y n β s stage →
          ∀ (x : ComplexPoint stage.P)
            (m : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨Opposite.op S⟩),
            (stage.M PUnit.unit).str m = 𝟙 S →
            (((stage.ev PUnit.unit).left.app ⟨Opposite.op S⟩).toFunctor.obj m).down.as = x.left →
            stage.pr i x ∈ L)
    (v : Fin n → OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ)
    (a : Fin n → ℕ)
    (hv : ∀ (Z : TopCat) (f : Z ⟶ borelApproximation (ComplexPoint Y.over) s),
      (∀ z, f z ∈ L) → ordinaryCohomologyPullback ℂ f.hom (v i) = 0) :
    finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
      (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
      (mem_representedStableMapNumericalFiber Y d) st v a = 0 := by
  classical
  have hzero := finiteBorelDescendantCoefficient_slot_add d (representedStableMapNumericalFiber Y d)
    Prod.fst (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
    (mem_representedStableMapNumericalFiber Y d) st v i 0 0 a
  rw [zero_add] at hzero
  refine Eq.trans ?_ (add_left_cancel ((add_zero _).trans hzero)).symm
  refine finiteBorelDescendantCoefficient_congr d (representedStableMapNumericalFiber Y d) Prod.fst
    (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
    (mem_representedStableMapNumericalFiber Y d) st v (Function.update v i 0) a ?_
  let _ := st.hausdorff
  let _ := st.charts
  let _ := st.compact
  let _ := st.integral
  let _ := st.noetherian
  let _ := st.projective
  let _ := st.finiteType
  intro c t xc e z
  obtain ⟨idx, _, q, V, k, w, hlift, hz⟩ :=
    projectiveCycleClass_chowProperPushforward_eq_sum (st.hM c) st.P
      st.hP (st.ev c) (st.proper c) t xc
  let kl (l : idx) : TopCat.of (ComplexPoint (V l)) ⟶ TopCat.of (ComplexPoint st.P) :=
    complexAnalytification.map (k l)
  let _ : Module ℚ (AlgebraicTopology.Singular.Homology ℂ
      (TopCat.of (ComplexPoint st.P)) (2 * t)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  let _ : Module ℚ ((AlgebraicTopology.Singular.CChains
      (TopCat.of (ComplexPoint st.P))).homology (2 * t)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  refine virtualBorelPushforward_congr_of_sum_homologyMap (2 * s) (2 * t)
    st.orientation st.p q (fun l => TopCat.of (ComplexPoint (V l)))
    kl w z ?_ _ _ ?_
  · have hz' : z = ∑ l, q l • AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (kl l) (w l) := hz
    rw [hz']
    refine (map_sum (AlgebraicTopology.Singular.qToCHomology
        (TopCat.of (ComplexPoint st.P)) (2 * t))
      (fun l => q l • AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (kl l) (w l))
      Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    refine (map_smul (AlgebraicTopology.Singular.qToCHomology
        (TopCat.of (ComplexPoint st.P)) (2 * t))
      (q l) (AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (kl l) (w l))).trans ?_
    exact congrArg (q l • ·) (qToCHomology_homologyMap (kl l) (2 * t) (w l))
  · intro l
    refine (externalCupProduct_precomp ℂ (kl l) n st.pr _).symm.trans ?_
    refine Eq.trans ?_ (externalCupProduct_precomp ℂ (kl l) n st.pr _)
    have hc : c.val.2 ∈ representedStableMapHomologyClasses Y.over d := by
      obtain ⟨hc1, hc2⟩ := (mem_representedStableMapNumericalFiber Y d c.val).mp c.property
      exact Eq.mp (congrArg (fun d' => c.val.2 ∈ representedStableMapHomologyClasses Y.over d') hc2)
        hc1
    have hpr := FiniteBorelDescendantStage.reindex_point_pr_mem st
      (fun _ : PUnit.{1} => c) PUnit.unit i L (hL c.val.2 hc _ (mark c))
    let g := fun r => kl l ≫ st.pr r
    have hvan : ordinaryCohomologyPullback ℂ (g i).hom (v i) = 0 := by
      apply hv
      intro z'
      obtain ⟨m, hm, hev⟩ := hlift l z'
      exact hpr (kl l z') m hm hev
    have he : (fun r => ordinaryCohomologyPullback ℂ (g r).hom (v r)) =
        (fun r => ordinaryCohomologyPullback ℂ (g r).hom (Function.update v i 0 r)) := by
      funext r
      by_cases hr : r = i
      · subst r
        rw [Function.update_self, map_zero, hvan]
      · rw [Function.update_of_ne hr]
    simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply]
    change (List.ofFn (fun r => ordinaryCohomologyPullback ℂ (g r).hom (v r))).prod =
      (List.ofFn (fun r => ordinaryCohomologyPullback ℂ (g r).hom (Function.update v i 0 r))).prod
    rw [he]

end HodgeAtoms
