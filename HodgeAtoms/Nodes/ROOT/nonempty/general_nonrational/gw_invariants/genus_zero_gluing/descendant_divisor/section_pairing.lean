module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.pairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.scheme_power_dup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.eFirst_eval_zero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.coherent_slice_comparison
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.def.stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme_hom_unique
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_divisor_pairing

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api

public section



open CategoryTheory AlgebraicGeometry AlgebraicTopology Opposite Bicategory
open CategoryTheory.Limits MonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped DirectSum Classical Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- A homogeneous class of even degree commutes with every element of the ordinary
cohomology ring with coefficients in any commutative ring `K`. -/
theorem ordinaryCohomologyRing_commute_of_even_ring (K : Type) [CommRing K]
    (F : Type) [TopologicalSpace F] {q : ℕ} (hq : Even q)
    (b : (TopCat.of F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q)
    (x : OrdinaryCohomologyRing F K) :
    Commute x (DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) d : Type)) q b) := by
  let H : ℕ → Type := fun d =>
    ↥((TopCat.of F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d)
  have hmul : ∀ {p q n : ℕ} (h : p + q = n) (a : H p) (b : H q),
      (DirectSum.of H p a * DirectSum.of H q b : OrdinaryCohomologyRing F K) =
        DirectSum.of H n
          ((TopCat.of F).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
            (λ_ (𝟙_ (ModuleCat.{0} K))).hom p q n h a b) := by
    intro p q n h a b
    subst h
    exact (singularCohomologyCupAlgebra (TopCat.of F) K).1 p q a b
  induction x using DirectSum.induction_on with
  | zero => exact Commute.zero_left _
  | add x y hx hy => exact hx.add_left hy
  | of p a =>
    have hcomm := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} K)
      (TopCat.of F) K (μ := (λ_ (𝟙_ (ModuleCat.{0} K))).hom)
      (by rw [braiding_tensorUnit_left, Category.assoc, MonoidalCategory.unitors_equal,
        Iso.inv_hom_id, Category.comp_id]) (p := p) (q := q) (n := p + q) rfl a b
    rw [(hq.mul_left p).neg_one_pow, one_zsmul] at hcomm
    exact (hmul rfl a b).trans
      ((congrArg (DirectSum.of H (p + q)) hcomm.symm).trans
        (hmul (Nat.add_comm q p) b a).symm)

/-- In the ordered external cup product, replacing the `i`-th entry by the product of a
fixed even-degree class `D` (pulled back along the `i`-th map) with that entry factors the
pullback of `D` out on the left. -/
theorem externalCupProduct_update_mul_even (K : Type) [CommRing K] {X Z : TopCat.{0}}
    (n : ℕ) (f : Fin n → (Z ⟶ X)) (i : Fin n) {q : ℕ} (hq : Even q)
    (D : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q)
    (α : Fin n → OrdinaryCohomologyRing X K) :
    externalCupProduct K n f (Function.update α i (DirectSum.of _ q D * α i)) =
      ordinaryCohomologyPullback K (f i).hom (DirectSum.of _ q D) *
        externalCupProduct K n f α := by
  classical
  rw [externalCupProduct_eq_list_prod, externalCupProduct_eq_list_prod]
  let Hx : ℕ → Type := fun d =>
    ↥(X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d)
  let Hz : ℕ → Type := fun d =>
    ↥(Z.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d)
  let u : OrdinaryCohomologyRing Z K :=
    ordinaryCohomologyPullback K (f i).hom (DirectSum.of Hx q D)
  let g : Fin n → OrdinaryCohomologyRing Z K := fun j =>
    ordinaryCohomologyPullback K (f j).hom (α j)
  have hlist : (fun j : Fin n => ordinaryCohomologyPullback K (f j).hom
      (Function.update α i (DirectSum.of _ q D * α i) j)) =
      Function.update g i (u * g i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, map_mul]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hcentral : ∀ x : OrdinaryCohomologyRing Z K, Commute x u := by
    intro x
    have hu : u = DirectSum.of Hz q (TopCat.singularCohomologyMap (f i) q D) := by
      dsimp only [u]
      exact (Stack.ordinaryCohomologyPullback_lof K (f i) q D).trans
        (DirectSum.lof_eq_of _ _ _ _ _)
    rw [hu]
    exact ordinaryCohomologyRing_commute_of_even_ring K Z hq
      (TopCat.singularCohomologyMap (f i) q D) x
  have hlistprod : ∀ (M : Type) [Monoid M] (u0 : M), (∀ x : M, Commute x u0) →
      ∀ (m : ℕ) (g0 : Fin m → M) (i0 : Fin m),
        (List.ofFn (Function.update g0 i0 (u0 * g0 i0))).prod =
          u0 * (List.ofFn g0).prod := by
    intro M _ u0 hu0 m
    induction m with
    | zero =>
      intro g0 i0
      exact Fin.elim0 i0
    | succ m ih =>
      intro g0 i0
      refine Fin.cases ?_ ?_ i0
      · rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
        have hsucc : (fun j : Fin m => (Function.update g0 0 (u0 * g0 0)) j.succ) =
            fun j : Fin m => g0 j.succ := by
          funext j
          exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
        rw [Function.update_self, hsucc, mul_assoc]
      · intro j
        have hhead : (Function.update g0 j.succ (u0 * g0 j.succ)) 0 = g0 0 := by
          exact Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
        have htail : (fun k : Fin m =>
              (Function.update g0 j.succ (u0 * g0 j.succ)) k.succ) =
            Function.update (fun l : Fin m => g0 l.succ) j
              (u0 * (fun l : Fin m => g0 l.succ) j) := by
          funext k
          simp only [Function.update_apply, Fin.succ_inj]
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, hhead, htail]
        rw [ih (fun l : Fin m => g0 l.succ) j]
        rw [← mul_assoc, (hu0 (g0 0)).eq, mul_assoc]
  have hprod := hlistprod (OrdinaryCohomologyRing Z K) u hcentral n g i
  rw [hlist]
  exact hprod

/-- Pulling back an external cup product along the duplicating morphism `Y^n → Y^{n+1}`
takes it to the external cup product with the duplicated coordinate multiplied by the
even-degree class. -/
theorem externalCupProduct_dup_cons_even (K : Type) [CommRing K]
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (i : Fin n) {q : ℕ} (hq : Even q)
    (D : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) q)
    (α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) K) :
    ordinaryCohomologyPullback K (complexAnalytification.map (schemePowerDup Y.over n i)).hom
        (externalCupProduct K (n + 1) (Stack.schemePowerProjTop Y.over (n + 1))
          (Fin.cons (DirectSum.of _ q D) α)) =
      externalCupProduct K n (Stack.schemePowerProjTop Y.over n)
        (Function.update α i (DirectSum.of _ q D * α i)) := by
  classical
  let f : Fin n → (TopCat.of (ComplexPoint (schemePower Y.over n)) ⟶
      TopCat.of (ComplexPoint Y.over)) := Stack.schemePowerProjTop Y.over n
  let f' : Fin (n + 1) → (TopCat.of (ComplexPoint (schemePower Y.over (n + 1))) ⟶
      TopCat.of (ComplexPoint Y.over)) := Stack.schemePowerProjTop Y.over (n + 1)
  have hcomp : (fun m : Fin (n + 1) =>
      complexAnalytification.map (schemePowerDup Y.over n i) ≫ f' m) =
      Fin.cons (f i) f := by
    funext m
    refine Fin.cases ?_ ?_ m
    · dsimp only [f, f', Stack.schemePowerProjTop]
      exact (complexAnalytification.map_comp (schemePowerDup Y.over n i)
        (Over.homMk (WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) 0)
          (WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) 0))).symm.trans
        (congrArg complexAnalytification.map (schemePowerDup_proj_zero Y.over n i))
    · intro j
      dsimp only [f, f', Stack.schemePowerProjTop]
      exact (complexAnalytification.map_comp (schemePowerDup Y.over n i)
        (Over.homMk (WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) j.succ)
          (WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) j.succ))).symm.trans
        (congrArg complexAnalytification.map (schemePowerDup_proj_succ Y.over n i j))
  have hHead : externalCupProduct K (n + 1) (Fin.cons (f i) f)
      (Fin.cons (DirectSum.of _ q D) α) =
      ordinaryCohomologyPullback K (f i).hom (DirectSum.of _ q D) *
        externalCupProduct K n f α := by
    simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.prod_cons,
      Fin.cons_zero, Fin.cons_succ]
    rfl
  have hpre := (externalCupProduct_precomp K
    (complexAnalytification.map (schemePowerDup Y.over n i)) (n + 1) f'
    (Fin.cons (DirectSum.of _ q D) α)).symm
  exact hpre.trans ((congrArg (fun g =>
      externalCupProduct K (n + 1) g (Fin.cons (DirectSum.of _ q D) α)) hcomp).trans
    (hHead.trans (externalCupProduct_update_mul_even K n f i hq D α).symm))

end HodgeAtoms

namespace HodgeAtoms.Stack

/-- On a family, a lift of the universal section duplicates the value of its marking. -/
theorem forgettingMarkedSection_evaluationTuple
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let F := (degreeStableMapProperty Y n β).fullsubcategory
    let G := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (σSlice : F ⟶ G)
      (_ : liftStrongTrans.{1} σSlice ≫ d.2.2.1 ≅ universalSections Y n β i)
      (U : Over (Spec (.of ℂ))) (η : F.obj ⟨op U⟩),
      let η' := (σSlice.app ⟨op U⟩).toFunctor.obj η
      (fun m : Fin (n + 1) => degreeEvaluationOver Y (n + 1) β U m η') =
        Fin.cons (degreeEvaluationOver Y n β U i η)
          (fun j : Fin n => degreeEvaluationOver Y n β U j η) := by
  intro F G d σSlice hLift U η η'
  obtain ⟨hEval0⟩ := actualStabilizationStableRange_eFirst_eval_zero Y n β hStable
  obtain ⟨θe, _⟩ := actualStabilizationStableRange_theta_and_coherent Y n β hStable
    d.1 d.2.1 d.2.2.1 rfl rfl rfl
  funext m
  refine Fin.cases ?_ ?_ m
  · let α0 : liftStrongTrans.{1} σSlice ≫ evaluationMorphisms Y (n + 1) β 0 ≅
        evaluationMorphisms Y n β i :=
      Bicategory.whiskerLeftIso (liftStrongTrans.{1} σSlice) hEval0.symm ≪≫
        (Bicategory.associator (liftStrongTrans.{1} σSlice) d.2.2.1
          (universalTargetMorphism Y n β)).symm ≪≫
        Bicategory.whiskerRightIso hLift (universalTargetMorphism Y n β)
    let φ0 := (α0.hom.as.app ⟨op U⟩).toNatTrans.app η
    apply Over.OverMorphism.ext
    simp only [Fin.cons_zero, degreeEvaluationOver_left_eq_eval]
    exact hom_eq (T := U.left) (yoneda.obj Y.scheme) φ0.down
  · intro j
    have h1 := firstMarkingStabilization_evaluationOver Y n β hStable
      U η' j
    have isoQ : liftStrongTrans.{1} σSlice ≫ liftStrongTrans.{1} d.1 ≅
        𝟙 (F.comp catULift.{1}) :=
      Bicategory.whiskerLeftIso (liftStrongTrans.{1} σSlice) θe.symm ≪≫
        (Bicategory.associator (liftStrongTrans.{1} σSlice) d.2.2.1
          (tautologicalCurve Y n β).2).symm ≪≫
        Bicategory.whiskerRightIso hLift (tautologicalCurve Y n β).2 ≪≫
        eqToIso (universalSections_comp_proj Y n β i)
    let φ := (isoQ.hom.as.app ⟨op U⟩).toNatTrans.app η
    let ψ := ((evaluationMorphisms Y n β j).app ⟨op U⟩).toFunctor.map φ
    refine h1.trans ?_
    apply Over.OverMorphism.ext
    simp only [Fin.cons_succ, degreeEvaluationOver_left_eq_eval]
    exact hom_eq (T := U.left) (yoneda.obj Y.scheme) ψ.down

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise description of a marked section together with its universal lift. -/
theorem forgettingMarkedSection_sliceLift
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (s : ForgettingMarkedSection Y n β hStable i) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let F := (degreeStableMapProperty Y n β).fullsubcategory
    let G := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∃ (σ : F ⟶ G), Nonempty (liftStrongTrans.{1} σ ≫ d.2.2.1 ≅ universalSections Y n β i) ∧
      ∀ (L : Scheme.{0}) (g : L ⟶ Spec (.of ℂ)),
        Nonempty (inclFibre (F := F) L g ⋙ (s.hom.left.app ⟨op L⟩).toFunctor ≅
          (σ.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) L g) := by
  intro F G d
  obtain ⟨σ, hσ, _⟩ := s.isLift
  refine ⟨σ, hσ, ?_⟩
  let r := StackOver.ofSliceMap
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n + 1) β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n + 1) β) σ
  have hr := StackOver.ofSliceMap_sliceComparison
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n + 1) β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n + 1) β) σ
  let t : ForgettingMarkedSection Y n β hStable i := ⟨r, σ, hσ, hr⟩
  obtain ⟨e⟩ := forgettingMarkedSection_unique Y n β hStable i s t
  obtain ⟨c, _⟩ := hr
  intro L g
  let eL : (s.hom.left.app ⟨op L⟩).toFunctor ≅ (r.left.app ⟨op L⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op L⟩)
  exact ⟨Functor.isoWhiskerLeft (inclFibre (F := F) L g) eL ≪≫ c L g⟩

/-- The section at marking `i` followed by the evaluation product at `n+1` agrees with the
evaluation product at `n` followed by the duplicating morphism `Y^n → Y^{n+1}`. -/
theorem forgettingMarkedSection_evaluationProduct
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (s : Stack.ForgettingMarkedSection Y n β hStable i) :
    let p := schemePowerDup Y.over n i
    let P : StackOver (Spec (.of ℂ)) :=
      ⟨schemeStack (schemePower Y.over n).left, schemeStackMap (schemePower Y.over n).hom⟩
    let P' : StackOver (Spec (.of ℂ)) :=
      ⟨schemeStack (schemePower Y.over (n + 1)).left,
        schemeStackMap (schemePower Y.over (n + 1)).hom⟩
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
    let ev' : StackOver.Hom M' P' := evaluationProductMorphism Y (n + 1) β
    ∃ dup : StackOver.Hom P P', dup.left = schemeStackMap p.left ∧
      (show M.toOver ⟶ P'.toOver from s.hom ≫ ev') =
        (show M.toOver ⟶ P'.toOver from ev ≫ dup) := by
  intro p P P' M M' ev ev'
  classical
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  let dup : StackOver.Hom P P' := Over.homMk (schemeStackMap p.left) (by
    change (schemeStackMap p.left).vcomp (schemeStackMap (schemePower Y.over (n + 1)).hom) =
      schemeStackMap (schemePower Y.over n).hom
    rw [← schemeStackMap_comp_eq, Over.w p])
  refine ⟨dup, rfl, ?_⟩
  apply Over.OverMorphism.ext
  apply strongTrans_eq_of_pt
  intro R x
  let F := (degreeStableMapProperty Y n β).fullsubcategory
  change (totalProj F).Fiber R at x
  rcases x with ⟨⟨T, η⟩, hT⟩
  change T.left = R at hT
  subst R
  rcases T with ⟨L, ⟨⟨⟩⟩, s0⟩
  obtain ⟨σSlice, ⟨hLift⟩, hCoh⟩ := forgettingMarkedSection_sliceLift Y n β hStable i s
  let η' := (σSlice.app ⟨op (Over.mk s0)⟩).toFunctor.obj η
  have σIso := (hCoh L s0).some.app η
  have hEv := hom_eq (yoneda.obj (schemePower Y.over (n + 1)).left)
    ((ev'.left.app ⟨op L⟩).toFunctor.map σIso.hom)
  have hTuple := forgettingMarkedSection_evaluationTuple Y n β hStable i σSlice hLift
    (Over.mk s0) η
  have hCompLift : (schemePowerLift Y.over (n + 1)
        (fun m => degreeEvaluationOver Y (n + 1) β (Over.mk s0) m η')).left =
      (schemePowerLift Y.over n
        (fun j => degreeEvaluationOver Y n β (Over.mk s0) j η)).left ≫ p.left := by
    rw [hTuple]
    exact congrArg CommaMorphism.left (schemePowerLift_comp_dup Y.over n i
      (fun j => degreeEvaluationOver Y n β (Over.mk s0) j η)).symm
  have comparison := hEv.trans
    ((evaluationProductMorphism_onFamily Y (n + 1) β L s0 η').trans hCompLift)
  exact comparison.trans (congrArg (· ≫ p.left)
    (evaluationProductMorphism_onFamily Y n β L s0 η).symm)

end HodgeAtoms.Stack

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- Pairing with the pushforward of a Chow class along a marked section equals the pairing
of the external cup product with the `i`-th class multiplied by `D`. -/
theorem descendantPairing_section_pushforward
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (s : Stack.ForgettingMarkedSection Y n β hStable i)
    (D : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (k : ℕ) :
    let M := Stack.stableMapDMRealization Y n β
    let M' := Stack.stableMapDMRealization Y (n + 1) β
    ∀ (hM : Stack.IsSeparatedDMFiniteType M) (hM' : Stack.IsSeparatedDMFiniteType M')
      (hσ : Stack.IsProperMorphismDMStacks hM hM' s.hom)
      (z : Stack.rationalChowGroup M.X (k : ℤ)),
      descendantPairing Y (n + 1) β k
          (Fin.cons (DirectSum.of (fun r : ℕ =>
            ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) 2 D) α)
          (Stack.chowProperPushforward ℂ (k : ℤ) hM hM' s.hom hσ z) =
        descendantPairing Y n β k
          (Function.update α i (DirectSum.of (fun r : ℕ =>
            ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) 2 D * α i)) z := by
  intro M M' hM hM' hσ z
  classical
  let Yn := schemePower Y.over n
  let Yn1 := schemePower Y.over (n + 1)
  let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  let P' : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn1.left, schemeStackMap Yn1.hom⟩
  let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
  let ev' : StackOver.Hom M' P' := evaluationProductMorphism Y (n + 1) β
  let p := schemePowerDup Y.over n i
  have props := schemePower_projective_integral Y n
  have props' := schemePower_projective_integral Y (n + 1)
  letI : AlgebraicGeometry.IsIntegral Yn.left := props.1
  letI : IsLocallyNoetherian Yn.left := props.2.1
  letI : IsProjective Yn.hom := props.2.2.1
  letI : LocallyOfFiniteType Yn.hom := props.2.2.2.1
  letI : IsSeparated Yn.hom := props.2.2.2.2.1
  letI : QuasiCompact Yn.hom := props.2.2.2.2.2
  letI : AlgebraicGeometry.IsIntegral Yn1.left := props'.1
  letI : IsLocallyNoetherian Yn1.left := props'.2.1
  letI : IsProjective Yn1.hom := props'.2.2.1
  letI : LocallyOfFiniteType Yn1.hom := props'.2.2.2.1
  letI : IsSeparated Yn1.hom := props'.2.2.2.2.1
  letI : QuasiCompact Yn1.hom := props'.2.2.2.2.2
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : Yn1.left.Over (Spec (.of ℂ)) := ⟨Yn1.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  letI : LocallyOfFiniteType (Yn1.left ↘ Spec (.of ℂ)) := props'.2.2.2.1
  have hProperComp : IsProper (p.left ≫ Yn1.hom) := by
    rw [Over.w p]
    infer_instance
  letI : IsProper p.left := IsProper.of_comp p.left Yn1.hom
  obtain ⟨dup, dup_eq, hfac⟩ :=
    Stack.forgettingMarkedSection_evaluationProduct Y n β hStable i s
  have hP : Stack.IsSeparatedDMFiniteType P := schemeStackOver_dm_ft Yn
  have hP' : Stack.IsSeparatedDMFiniteType P' := schemeStackOver_dm_ft Yn1
  have hMProper := (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  have hM'Proper := (Stack.stableMapDMRealization_properties.{0} Y (n + 1) β).2.2.2.2.2
  have hEv : Stack.IsProperMorphismDMStacks hM hP ev :=
    Stack.properDMStack_hom_isProper hM hP hMProper ev
  have hEv' : Stack.IsProperMorphismDMStacks hM' hP' ev' :=
    Stack.properDMStack_hom_isProper hM' hP' hM'Proper ev'
  have hDup : Stack.IsProperMorphismDMStacks hP hP' dup :=
    Stack.properDMStack_hom_isProper hP hP' (Stack.schemeStackOver_isProper Yn) dup
  let pTop : TopCat.of (ComplexPoint Yn) ⟶ TopCat.of (ComplexPoint Yn1) :=
    complexAnalytification.map p
  have hE : Stack.evaluationCycleClass Y (n + 1) β k
        (Stack.chowProperPushforward ℂ (k : ℤ) hM hM' s.hom hσ z) =
      homologyMap ℚ (2 * k) pTop (Stack.evaluationCycleClass Y n β k z) := by
    unfold Stack.evaluationCycleClass
    dsimp only
    have hChow1 :
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn1.left (k : ℤ)).choose.toAddMonoidHom =
          Stack.chowGroupSchemeStackHom ℂ Yn1.left (k : ℤ) :=
      Stack.chowGroupSchemeStackHom_eq_of_compat ℂ Yn1.left (k : ℤ) _
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn1.left (k : ℤ)).choose_spec
    have hChow0 :
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (k : ℤ)).choose.toAddMonoidHom =
          Stack.chowGroupSchemeStackHom ℂ Yn.left (k : ℤ) :=
      Stack.chowGroupSchemeStackHom_eq_of_compat ℂ Yn.left (k : ℤ) _
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (k : ℤ)).choose_spec
    rw [← hChow1, ← hChow0]
    let e1 := (exists_addEquiv_chowGroup_schemeStack ℂ Yn1.left (k : ℤ)).choose
    let e0 := (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (k : ℤ)).choose
    let a0 : Stack.rationalChowGroup P.X (k : ℤ) :=
      Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev hEv z
    let pushed := Stack.chowProperPushforward ℂ (k : ℤ) hM hM' s.hom hσ z
    let pushed2 : Stack.rationalChowGroup P'.X (k : ℤ) :=
      Stack.chowProperPushforward ℂ (k : ℤ) hM' hP' ev' hEv' pushed
    have hcomp1 := LinearMap.congr_fun
      (Stack.chowProperPushforward_comp ℂ (k : ℤ) hM hM' hP' s.hom ev' hσ hEv').2 z
    have hcomp2 := LinearMap.congr_fun
      (Stack.chowProperPushforward_comp ℂ (k : ℤ) hM hP hP' ev dup hEv hDup).2 z
    have hpush_eq :
        Stack.chowProperPushforward ℂ (k : ℤ) hM hP'
          (show M.toOver ⟶ P'.toOver from s.hom ≫ ev')
          (Stack.dmStackProperComposition hM hM' hP' s.hom ev' hσ hEv') z =
        Stack.chowProperPushforward ℂ (k : ℤ) hM hP'
          (show M.toOver ⟶ P'.toOver from ev ≫ dup)
          (Stack.dmStackProperComposition hM hP hP' ev dup hEv hDup) z := by
      refine Eq.mp (congrArg (fun r =>
          ∀ hp : Stack.IsProperMorphismDMStacks hM hP' r,
            Stack.chowProperPushforward ℂ (k : ℤ) hM hP' r hp z =
              Stack.chowProperPushforward ℂ (k : ℤ) hM hP'
                (show M.toOver ⟶ P'.toOver from ev ≫ dup)
                (Stack.dmStackProperComposition hM hP hP' ev dup hEv hDup) z)
        hfac.symm) (fun _ => rfl) _
    have hpush2 : pushed2 =
        Stack.chowProperPushforward ℂ (k : ℤ) hP hP' dup hDup a0 :=
      hcomp1.symm.trans (hpush_eq.trans hcomp2)
    have hAgree := Stack.schemeStack_chowProperPushforward ℂ Yn Yn1 p (k : ℤ)
      hP hP' dup dup_eq hDup a0
    have hArg :
        LinearMap.lTensor ℚ e1.toAddMonoidHom.toIntLinearMap pushed2 =
          TensorProduct.map LinearMap.id
            (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap
            (LinearMap.lTensor ℚ e0.toAddMonoidHom.toIntLinearMap a0) :=
      (congrArg (LinearMap.lTensor ℚ e1.toAddMonoidHom.toIntLinearMap) hpush2).trans hAgree
    have hproj := HodgeAtoms.projectiveCycleClass_proper_pushforward Yn Yn1 p k
      (LinearMap.lTensor ℚ e0.toAddMonoidHom.toIntLinearMap a0)
    dsimp only [pTop, Yn, Yn1, e1, e0, pushed, pushed2, ev, ev', a0] at hproj ⊢
    exact (congrArg (HodgeAtoms.projectiveCycleClass Yn1 (k : ℤ)) hArg).trans hproj
  rw [descendantPairing_eq, descendantPairing_eq, hE]
  let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  let H : ℕ → Type := fun r =>
    ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
  let TPn := TopCat.of (ComplexPoint Yn)
  let TPn1 := TopCat.of (ComplexPoint Yn1)
  let f : Fin n → (TPn ⟶ TY) := Stack.schemePowerProjTop Y.over n
  let f' : Fin (n + 1) → (TPn1 ⟶ TY) := Stack.schemePowerProjTop Y.over (n + 1)
  let A' := (externalCupProduct ℚ (n + 1) f' (Fin.cons (DirectSum.of H 2 D) α)) (2 * k)
  let A2 := (externalCupProduct ℚ n f (Function.update α i (DirectSum.of H 2 D * α i))) (2 * k)
  change mixedKroneckerPairing ℚ TPn1 (2 * k) A'
      (homologyMap ℚ (2 * k) pTop (Stack.evaluationCycleClass Y n β k z)) =
    mixedKroneckerPairing ℚ TPn (2 * k) A2 (Stack.evaluationCycleClass Y n β k z)
  rw [← HodgeAtoms.mixedKroneckerPairing_naturality ℚ pTop (2 * k) A'
    (Stack.evaluationCycleClass Y n β k z)]
  have hWcomp : TopCat.singularCohomologyMap pTop (2 * k) A' = A2 := by
    have h := Stack.ordinaryCohomologyPullback_apply ℚ pTop
      (externalCupProduct ℚ (n + 1) f' (Fin.cons (DirectSum.of H 2 D) α)) (2 * k)
    exact h.symm.trans (congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint Yn) ℚ =>
      x (2 * k)) (externalCupProduct_dup_cons_even ℚ Y n i even_two D α))
  rw [hWcomp]

end HodgeAtoms
