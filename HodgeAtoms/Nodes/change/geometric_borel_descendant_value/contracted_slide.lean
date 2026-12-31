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
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_point
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

private theorem atStage_eq_borelStageRestriction
    (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (s : ℕ) (x : BorelCohomologyRing Z ℂ) :
    (DirectSum.toModule ℂ ℕ (DirectSum ℕ (borelStageFamily Z s)) fun j =>
      (DirectSum.lof ℂ ℕ (borelStageFamily Z s) j).comp
        (if h : s ≤ j then
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (finiteModelInclusion Z s j h).op).hom
        else
          let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
          (LinearEquiv.ofBijective
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion Z j s hj).op).hom
            (finiteBorelCohomologyStability Z j s j hj (by omega))).symm.toLinearMap)) x =
      borelStageRestriction Z s x := by
  let φ : ∀ j, borelRingFamily Z j →ₗ[ℂ] DirectSum ℕ (borelStageFamily Z s) := fun j =>
    (DirectSum.lof ℂ ℕ (borelStageFamily Z s) j).comp
      (if h : s ≤ j then
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
          (finiteModelInclusion Z s j h).op).hom
      else
        let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
        (LinearEquiv.ofBijective
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (finiteModelInclusion Z j s hj).op).hom
          (finiteBorelCohomologyStability Z j s j hj (by omega))).symm.toLinearMap)
  change DirectSum.toModule ℂ ℕ (DirectSum ℕ (borelStageFamily Z s)) φ x =
    borelStageRestriction Z s x
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of j a =>
    rw [← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Z) j a, DirectSum.toModule_lof,
      borelStageRestriction_of Z s j a]
    dsimp only [φ]
    rw [LinearMap.comp_apply]
    congr 1
    by_cases h : s ≤ j
    · exact congrArg (fun L : borelRingFamily Z j →ₗ[ℂ] borelStageFamily Z s j => L a)
        ((dite_eq_left h).trans (borelStageComponent_of_le h).symm)
    · exact congrArg (fun L : borelRingFamily Z j →ₗ[ℂ] borelStageFamily Z s j => L a)
        ((dite_eq_right h).trans (borelStageComponent_of_lt h).symm)
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- Let `f : Y → B` be an equivariant map of smooth projective varieties with torus action, the
actions on complex points being the ones induced by the algebraic actions, `d` a
numerical curve class of `Y` contracted by `f`, and `u` a class of degree two on `B`. In an
equivariant descendant invariant of class `d`, a factor `f^* u` can be moved from one marked
insertion to another: every stable map of class `d` is constant after composition with `f`, so
all its marked points have the same image in `B`. -/
@[blueprint "geometric_borel_descendant_value_contracted_slide"]
theorem isGeometricBorelDescendantValue_contracted_slide
    (Y B : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    [ModObj (T).X B.over] [MulAction ℂˣ (ComplexPoint B.over)]
    [ContinuousSMul ℂˣ (ComplexPoint B.over)]
    (actionY : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (actionB : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint B.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : ComplexPoint B.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (f : Y.over ⟶ B.over) [IsProper f.left] (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (hfT : IsModHom (T).X f)
    (hf : ∀ (t : ℂˣ) (y : ComplexPoint Y.over),
      Point.continuousMap f (t • y) = t • Point.continuousMap f y)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    (u : BorelCohomologyRing (ComplexPoint B.over) ℂ) (hu : ∀ q, q ≠ 2 → u q = 0)
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ)
    (i j : Fin n) (hij : i ≠ j) (x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y n d
      (Function.update (Function.update ins i
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap f) hf u * x)) j y) a p) :
    IsGeometricBorelDescendantValue Y n d
      (Function.update (Function.update ins i x) j
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap f) hf u * y)) a p := by
  refine IsGeometricBorelDescendantValue.congr_insertions Y n d _ _ a p ?_ hp
  intro stages mark s
  let h_s : borelApproximation (ComplexPoint Y.over) s ⟶
      borelApproximation (ComplexPoint B.over) s :=
    borelApproximationMap (Point.continuousMap f) hf s
  let u_s : OrdinaryCohomologyRing (borelApproximation (ComplexPoint B.over) s) ℂ :=
    borelStageRestriction (ComplexPoint B.over) s u
  have hu_of : u = DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint B.over)) 2 (u 2) := by
    refine DFinsupp.ext fun q => ?_
    rw [DirectSum.lof_eq_of]
    by_cases hq : q = 2
    · subst hq
      exact (DirectSum.of_eq_same (β := borelRingFamily (ComplexPoint B.over)) 2 (u 2)).symm
    · exact (hu q hq).trans
        (DirectSum.of_eq_of_ne (β := borelRingFamily (ComplexPoint B.over)) 2 q (u 2) hq).symm
  have hu_s : ∀ q, q ≠ 2 → u_s q = 0 := by
    intro q hq
    change (borelStageRestriction (ComplexPoint B.over) s u) q = 0
    rw [hu_of, borelStageRestriction_of, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne (β := borelStageFamily (ComplexPoint B.over) s) 2 q _ hq
  have hpull_mul (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
      borelStageRestriction (ComplexPoint Y.over) s
          (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap f) hf u * z) =
        ordinaryCohomologyPullback ℂ h_s.hom u_s *
          borelStageRestriction (ComplexPoint Y.over) s z := by
    rw [borelStageRestriction_mul]
    congr 1
    exact LinearMap.congr_fun
      (borelStageRestriction_naturality (Point.continuousMap f) hf s) u
  let ins_s : Fin n → OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ :=
    fun r => borelStageRestriction (ComplexPoint Y.over) s (ins r)
  let x_s : OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ :=
    borelStageRestriction (ComplexPoint Y.over) s x
  let y_s : OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ :=
    borelStageRestriction (ComplexPoint Y.over) s y
  have hlhs_ins :
      (fun r => (DirectSum.toModule ℂ ℕ (DirectSum ℕ (borelStageFamily (ComplexPoint Y.over) s))
          fun j =>
            (DirectSum.lof ℂ ℕ (borelStageFamily (ComplexPoint Y.over) s) j).comp
              (if h : s ≤ j then
                ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                  (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
              else
                let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
                (LinearEquiv.ofBijective
                  ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                    (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
                  (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj
                    (by omega))).symm.toLinearMap))
          (Function.update (Function.update ins i
            (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap f) hf u * x)) j y r)) =
        Function.update (Function.update ins_s i
          (ordinaryCohomologyPullback ℂ h_s.hom u_s * x_s)) j y_s := by
    funext r
    rw [atStage_eq_borelStageRestriction]
    by_cases hrj : r = j
    · subst hrj
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hrj, Function.update_of_ne hrj]
      by_cases hri : r = i
      · subst hri
        rw [Function.update_self, Function.update_self]
        exact hpull_mul x
      · rw [Function.update_of_ne hri, Function.update_of_ne hri]
  have hrhs_ins :
      (fun r => (DirectSum.toModule ℂ ℕ (DirectSum ℕ (borelStageFamily (ComplexPoint Y.over) s))
          fun j =>
            (DirectSum.lof ℂ ℕ (borelStageFamily (ComplexPoint Y.over) s) j).comp
              (if h : s ≤ j then
                ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                  (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
              else
                let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
                (LinearEquiv.ofBijective
                  ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                    (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
                  (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj
                    (by omega))).symm.toLinearMap))
          (Function.update (Function.update ins i x) j
            (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap f) hf u * y) r)) =
        Function.update (Function.update ins_s i x_s) j
          (ordinaryCohomologyPullback ℂ h_s.hom u_s * y_s) := by
    funext r
    rw [atStage_eq_borelStageRestriction]
    by_cases hrj : r = j
    · subst hrj
      rw [Function.update_self, Function.update_self]
      exact hpull_mul y
    · rw [Function.update_of_ne hrj, Function.update_of_ne hrj]
      by_cases hri : r = i
      · subst hri
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hri, Function.update_of_ne hri]
  rw [hlhs_ins, hrhs_ins]
  refine finiteBorelDescendantCoefficient_congr d (representedStableMapNumericalFiber Y d) Prod.fst
    (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
    (mem_representedStableMapNumericalFiber Y d) (stages s) _ _ a ?_
  let _ := (stages s).hausdorff
  let _ := (stages s).charts
  let _ := (stages s).compact
  let _ := (stages s).integral
  let _ := (stages s).noetherian
  let _ := (stages s).projective
  let _ := (stages s).finiteType
  intro c t xc e z
  obtain ⟨idx, _, q, V, k, w, hlift, hz⟩ :=
    projectiveCycleClass_chowProperPushforward_eq_sum ((stages s).hM c) (stages s).P
      (stages s).hP ((stages s).ev c) ((stages s).proper c) t xc
  let kl (l : idx) : TopCat.of (ComplexPoint (V l)) ⟶ TopCat.of (ComplexPoint (stages s).P) :=
    complexAnalytification.map (k l)
  let _ : Module ℚ (AlgebraicTopology.Singular.Homology ℂ
      (TopCat.of (ComplexPoint (stages s).P)) (2 * t)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  let _ : Module ℚ ((AlgebraicTopology.Singular.CChains
      (TopCat.of (ComplexPoint (stages s).P))).homology (2 * t)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  refine virtualBorelPushforward_congr_of_sum_homologyMap (2 * s) (2 * t)
    (stages s).orientation (stages s).p q (fun l => TopCat.of (ComplexPoint (V l)))
    kl w z ?_ _ _ ?_
  · have hz' : z = ∑ l, q l • AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (kl l) (w l) := hz
    rw [hz']
    refine (map_sum (AlgebraicTopology.Singular.qToCHomology
        (TopCat.of (ComplexPoint (stages s).P)) (2 * t))
      (fun l => q l • AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (kl l) (w l))
      Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    refine (map_smul (AlgebraicTopology.Singular.qToCHomology
        (TopCat.of (ComplexPoint (stages s).P)) (2 * t))
      (q l) (AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (kl l) (w l))).trans ?_
    exact congrArg (q l • ·) (qToCHomology_homologyMap (kl l) (2 * t) (w l))
  · intro l
    refine (externalCupProduct_precomp ℂ (kl l) n (stages s).pr _).symm.trans ?_
    refine Eq.trans ?_ (externalCupProduct_precomp ℂ (kl l) n (stages s).pr _)
    refine externalCupProduct_slide_of_pullback_eq n
      (fun r => kl l ≫ (stages s).pr r) h_s i j hij ?_ u_s hu_s
      ins_s x_s y_s
    ext v
    obtain ⟨m, hm, hev⟩ := hlift l v
    have hpt : kl l v =
        Over.homMk ((((stages s).ev c).left.app ⟨Opposite.op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj m).down.as
          (by
            change ((((stages s).ev c).left.app ⟨Opposite.op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj m).down.as ≫
              (stages s).P.hom = 𝟙 _
            have hstr := HodgeAtoms.Stack.StackOver.Hom.str_app ((stages s).ev c)
              (Spec (CommRingCat.of ℂ)) m
            exact hstr.trans hm) :=
      Over.OverMorphism.ext hev.symm
    have hc : c.val.2 ∈ representedStableMapHomologyClasses Y.over d := by
      obtain ⟨hc1, hc2⟩ := (mem_representedStableMapNumericalFiber Y d c.val).mp c.property
      exact Eq.mp (congrArg (fun d' => c.val.2 ∈ representedStableMapHomologyClasses Y.over d') hc2)
        hc1
    have hpr := FiniteBorelDescendantStage.reindex_point_pr_eq (stages s)
      (fun _ : PUnit.{1} => c) PUnit.unit h_s i j m hm
      (fun m' hm' => stage_pr_contracted_on_ev Y B f hbase hf d hd hc (mark s c) i j m' hm')
    change h_s ((stages s).pr i (kl l v)) = h_s ((stages s).pr j (kl l v))
    rw [hpt]
    exact hpr

end HodgeAtoms
