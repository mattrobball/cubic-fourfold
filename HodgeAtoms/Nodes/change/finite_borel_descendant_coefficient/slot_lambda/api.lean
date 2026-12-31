module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.linear.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.projective_restriction

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The restriction of the equivariant parameter to a finite stage is the pullback of the
weight-one Chern class along the finite-model projective projection. -/
theorem borelStageRestriction_borelLambda
    (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) :
    borelStageRestriction Z s (borelLambda Z ℂ) =
      DirectSum.of (borelStageFamily Z s) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom
          (weightOneChernClass s)) := by
  classical
  have hcomp : borelLambda Z ℂ 2 =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection Z 2)) 2).hom (weightOneChernClass 2) :=
    borelLambda_component_two_eq (Y := Z)
  rw [← of_borelLambda_two Z ℂ,
    ← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Z) 2 (borelLambda Z ℂ 2),
    borelStageRestriction_of Z s 2 (borelLambda Z ℂ 2),
    ← DirectSum.lof_eq_of ℂ ℕ (borelStageFamily Z s) 2
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom (weightOneChernClass s))]
  congr 1
  by_cases h : s ≤ 2
  · rw [borelStageComponent_of_le h]
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion Z s 2 h) 2).hom (borelLambda Z ℂ 2)
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion Z s 2 h) 2).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (finiteModelProjectiveProjection Z 2)) 2).hom
              (weightOneChernClass 2)) := by rw [hcomp]
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion Z s 2 h ≫ TopCat.ofHom (finiteModelProjectiveProjection Z 2))
            2).hom (weightOneChernClass 2) :=
            (pull_comp (finiteModelInclusion Z s 2 h)
              (TopCat.ofHom (finiteModelProjectiveProjection Z 2)) 2
              (weightOneChernClass 2))
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection Z s) ≫ TopCat.ofHom (cpIncl h)) 2).hom
              (weightOneChernClass 2) :=
            congrArg (fun φ => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
              (k := ℂ) (M := ModuleCat.of ℂ ℂ) φ 2).hom (weightOneChernClass 2))
              (finiteModelInclusion_proj h)
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (cpIncl h)) 2).hom
                (weightOneChernClass 2)) :=
            (pull_comp (TopCat.ofHom (finiteModelProjectiveProjection Z s))
              (TopCat.ofHom (cpIncl h)) 2 (weightOneChernClass 2)).symm
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom
              (weightOneChernClass s) := by rw [weightOneChernClass_cpIncl h]
  · let hj : 2 ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [borelStageComponent_of_lt h]
    have hkey : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z 2 s hj) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Z s))
          2).hom (weightOneChernClass s)) = (borelLambda Z ℂ) 2 := by
      have step1 := pull_comp (finiteModelInclusion Z 2 s hj)
        (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2 (weightOneChernClass s)
      have step2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z 2 s hj ≫
              TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom
            (weightOneChernClass s) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection Z 2) ≫
              TopCat.ofHom (cpIncl hj)) 2).hom (weightOneChernClass s) := by
        rw [finiteModelInclusion_proj hj]
      have step3 := (pull_comp (TopCat.ofHom (finiteModelProjectiveProjection Z 2))
        (TopCat.ofHom (cpIncl hj)) 2 (weightOneChernClass s)).symm
      have step4 := congrArg ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection Z 2)) 2).hom)
        (weightOneChernClass_cpIncl hj)
      exact (((step1.trans step2).trans step3).trans step4).trans hcomp.symm
    exact (LinearEquiv.symm_apply_eq
      (LinearEquiv.ofBijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z 2 s hj) 2).hom
        (finiteBorelCohomologyStability Z 2 s 2 hj (by omega)))).mpr
      (hkey.symm.trans rfl)

/-- The finite-stage descendant coefficient with the slot `i` insertion multiplied by the
degree-two equivariant parameter is the `λB`-cup of the original coefficient, read through the
inverse total-cohomology comparison, where `λB` is the pullback of the weight-one Chern class
from `ℙ^s` along the finite-model projective projection of the base. -/
theorem finiteBorelDescendantCoefficient_slot_lambda
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (s : ℕ)
    (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ c : representedStableMapNumericalFiber Y d,
      IsGeometricStableMapBorelStage Y n c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c)))
    (gamma : Fin n → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
    (i : Fin n) (a : Fin n → ℕ) :
    cohomologyInvTotal
        (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) stage
          (Function.update gamma i
            (borelStageRestriction (ComplexPoint Y.over) s
              (borelLambda (ComplexPoint Y.over) ℂ) * gamma i)) a) =
      cupL ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection PUnit s)) 2).hom (weightOneChernClass s))
        (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) stage gamma a) := by
  classical
  let := stage.hausdorff
  let := stage.charts
  let := stage.compact
  let := stage.integral
  let := stage.noetherian
  let := stage.projective
  let := stage.finiteType
  let lamB : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      (borelApproximation PUnit s) 2 : Type) :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (finiteModelProjectiveProjection PUnit s)) 2).hom (weightOneChernClass s)
  unfold finiteBorelDescendantCoefficient
  dsimp only
  by_cases h : d = 0 ∧ n < 3
  · rw [ite_eq_left h, ite_eq_left h, map_zero, map_zero]
  · rw [ite_eq_right h, ite_eq_right h, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have huα : ∀ α : DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P)),
        DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) 2
            ((TopCat.singularCohomologyMap stage.p 2).hom lamB) * α =
          cupIn stage.p lamB α := by
      intro α
      induction α using DirectSum.induction_on with
      | zero => simp
      | add α β hα hβ => rw [mul_add, hα, hβ, map_add]
      | of j y =>
        rw [cupIn_of,
          (ordinaryCohomologyRing_commute_of_even (ComplexPoint stage.P) ⟨1, rfl⟩
            ((TopCat.singularCohomologyMap stage.p 2).hom lamB)
            (DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) j y)).eq.symm,
          (singularCohomologyCupAlgebra (TopCat.of (ComplexPoint stage.P)) ℂ).1 j 2 y
            ((TopCat.singularCohomologyMap stage.p 2).hom lamB)]
        congr 1
        have hμ : (β_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
            (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom = (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
          rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
            Category.comp_id]
        have hc := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} ℂ)
          (TopCat.of (ComplexPoint stage.P)) ℂ (μ := (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom) hμ
          (p := 2) (q := j) (n := j + 2) (by omega)
          ((TopCat.singularCohomologyMap stage.p 2).hom lamB) y
        rw [(show (-1 : ℤ) ^ (2 * j) = 1 from (show Even (2 * j) from ⟨j, by omega⟩).neg_one_pow),
          one_zsmul] at hc
        exact hc
    have hlist : ∀ (l : List (DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P))))
        (idx : ℕ) (hi : idx < l.length)
        (u y : DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P))),
        l[idx]'hi = y → (∀ z ∈ l, Commute u z) →
        (l.set idx (u * y)).prod = u * l.prod := by
      intro l idx hi u y hidx hcomm
      induction l generalizing idx with
      | nil => simp at hi
      | cons a l ih =>
        cases idx with
        | zero =>
          simp only [List.getElem_cons_zero] at hidx
          show (u * y) * l.prod = u * (a * l.prod)
          subst hidx
          rw [mul_assoc]
        | succ idx =>
          simp only [List.getElem_cons_succ] at hidx
          show (a * (l.set idx (u * y)).prod) = u * (a * l.prod)
          rw [ih idx (by simpa using hi) hidx
            (fun z hz => hcomm z (List.mem_cons_of_mem a hz)),
            ← mul_assoc, (hcomm a List.mem_cons_self).symm, mul_assoc]
    set G : Fin n → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) →
      DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P)) :=
      fun j => DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P)))
        (fun t => (DirectSum.lof ℂ ℕ (Hβ : TopCat.of (ComplexPoint stage.P)) t).comp
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) t).map
            ((stage.pr j).op)).hom)) with hG
    have hGof : ∀ t (x : (Hβ : borelApproximation (ComplexPoint Y.over) s) t),
        G i (DirectSum.of (Hβ : borelApproximation (ComplexPoint Y.over) s) t x) =
          DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) t
            (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) t).map
              ((stage.pr i).op)).hom x) := by
      intro t x
      rw [congrFun hG i]
      exact DirectSum.toModule_lof (M := fun t => ↥(TopCat.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint Y.over) s) t))
        ℂ t x
    have hadd : ∀ x y : DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s),
        G i (x + y) = G i x + G i y := by
      intro x y
      rw [congrFun hG i]
      exact map_add _ x y
    have hzero : G i 0 = 0 := by
      rw [congrFun hG i]
      exact map_zero _
    have hmul : ∀ x y : DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s),
        G i (x * y) = G i x * G i y := by
      intro x y
      induction x using DirectSum.induction_on with
      | zero => rw [zero_mul, hzero, zero_mul]
      | add a b ha hb =>
        rw [add_mul, hadd, ha, hb, hadd, add_mul]
      | of p a' =>
        induction y using DirectSum.induction_on with
        | zero => rw [mul_zero, hzero, mul_zero]
        | add b c hb hc =>
          rw [mul_add, hadd, hb, hc, hadd, mul_add]
        | of q b =>
          have hy := (singularCohomologyCupAlgebra (borelApproximation (ComplexPoint Y.over) s) ℂ).1
            p q a' b
          calc G i ((DirectSum.of (Hβ : borelApproximation (ComplexPoint Y.over) s) p a') *
                    (DirectSum.of (Hβ : borelApproximation (ComplexPoint Y.over) s) q b))
              = G i ((DirectSum.of (Hβ : borelApproximation (ComplexPoint Y.over) s) (p + q))
                  ((borelApproximation (ComplexPoint Y.over) s).singularCup ℂ
                    (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl a' b)) :=
                congrArg (G i) hy
            _ = DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) (p + q)
                  (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
                    (p + q)).map ((stage.pr i).op)).hom
                    ((borelApproximation (ComplexPoint Y.over) s).singularCup ℂ
                      (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
                      a' b)) :=
                hGof (p + q) _
            _ = DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) (p + q)
                  ((TopCat.of (ComplexPoint stage.P)).singularCup ℂ
                    (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
                    (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                      (ModuleCat.of ℂ ℂ) p).map ((stage.pr i).op)).hom a')
                    (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                      (ModuleCat.of ℂ ℂ) q).map ((stage.pr i).op)).hom b)) :=
                congrArg (DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) (p + q))
                  (by simp only [TauCeti.singularCohomologyFunctor_map, Opposite.unop_op]
                      exact (singularCup_naturality_hom (stage.pr i) p q a' b).symm)
            _ = DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) p
                  (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                    (ModuleCat.of ℂ ℂ) p).map ((stage.pr i).op)).hom a') *
                DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) q
                  (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                    (ModuleCat.of ℂ ℂ) q).map ((stage.pr i).op)).hom b) :=
                ((singularCohomologyCupAlgebra (TopCat.of (ComplexPoint stage.P)) ℂ).1 p q
                  (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                    (ModuleCat.of ℂ ℂ) p).map ((stage.pr i).op)).hom a')
                  (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                    (ModuleCat.of ℂ ℂ) q).map ((stage.pr i).op)).hom b)).symm
            _ = G i (DirectSum.of (Hβ : borelApproximation (ComplexPoint Y.over) s) p a') *
                G i (DirectSum.of (Hβ : borelApproximation (ComplexPoint Y.over) s) q b) := by
                rw [← hGof p a', ← hGof q b]
    have hGlambda : G i (borelStageRestriction (ComplexPoint Y.over) s
          (borelLambda (ComplexPoint Y.over) ℂ)) =
        DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) 2
          ((TopCat.singularCohomologyMap stage.p 2).hom lamB) := by
      rw [congrFun hG i, borelStageRestriction_borelLambda,
        ← DirectSum.lof_eq_of ℂ ℕ (borelStageFamily (ComplexPoint Y.over) s) 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint Y.over) s))
            2).hom (weightOneChernClass s))]
      refine (DirectSum.toModule_lof ℂ 2 _).trans ?_
      change DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) 2
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
            ((stage.pr i).op)).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint Y.over) s))
              2).hom (weightOneChernClass s))) = _
      simp only [TauCeti.singularCohomologyFunctor_map, Opposite.unop_op]
      have hs := geometricBorelStage_pr_stageLambda_eq (mark c) i
      exact congrArg (DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) 2) hs
    have hidx : (List.ofFn (fun j => G j (gamma j)))[i.val]'(by simp) =
        G i (gamma i) := by
      obtain ⟨v, hv⟩ := i
      rw [List.getElem_ofFn]
    have hins : ((List.ofFn (fun j => G j (gamma j))).set i.val
          (DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) 2
            ((TopCat.singularCohomologyMap stage.p 2).hom lamB) *
            G i (gamma i))).prod =
        cupIn stage.p lamB ((List.ofFn (fun j => G j (gamma j))).prod) := by
      have h1 := hlist (List.ofFn fun j => G j (gamma j)) i.val (by simp)
        (DirectSum.of (Hβ : TopCat.of (ComplexPoint stage.P)) 2
          ((TopCat.singularCohomologyMap stage.p 2).hom lamB))
        (G i (gamma i)) hidx
        (fun z hz => by
          rw [List.mem_ofFn] at hz
          obtain ⟨j, rfl⟩ := hz
          exact (ordinaryCohomologyRing_commute_of_even (ComplexPoint stage.P) ⟨1, rfl⟩
            ((TopCat.singularCohomologyMap stage.p 2).hom lamB) (G j (gamma j))).symm)
      rw [h1, huα]
    rw [listOfFnUpdate G gamma i
        (borelStageRestriction (ComplexPoint Y.over) s (borelLambda (ComplexPoint Y.over) ℂ) *
          gamma i),
      hmul, hGlambda, hins]
    split_ifs with ht
    · exact virtualBorelPushforward_cup_degree_two (2 * s) _ stage.orientation stage.p _ lamB _
    · rw [map_zero, map_zero]
