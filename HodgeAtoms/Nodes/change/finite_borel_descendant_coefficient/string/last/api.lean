module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import all HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_cycle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.coefficients
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

/-- Raising the last power once applies just the final cotangent operator. -/
theorem stageCappedCycle_last_succ {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (A : FiniteBorelDescendantStage C (n + 1) a b Y B) (x : C) (k : ℕ) :
    let w := stageCappedCycle A x (fun i => if i.val = n then k else 0)
    stageCappedCycle A x (fun i => if i.val = n then k + 1 else 0) =
      ⟨w.1 - 1, A.psi x (Fin.last n) w.1 w.2⟩ := by
  have hw (t : ℕ) :
      (List.ofFn fun i : Fin (n + 1) =>
        List.replicate (if i.val = n then t else 0) i).flatten =
        List.replicate t (Fin.last n) := by
    have h : (fun i : Fin n => List.replicate
        (if i.castSucc.val = n then t else 0) i.castSucc) =
        fun _ : Fin n => ([] : List (Fin (n + 1))) := by
      funext i
      rw [ite_eq_right (show i.castSucc.val ≠ n from i.isLt.ne)]
      rfl
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, h,
      List.ofFn_const, List.flatten_replicate_nil, Fin.val_last, ite_eq_left rfl]
    simp
  dsimp only [stageCappedCycle]
  rw [hw (k + 1), hw k, List.replicate_succ', List.foldl_append]
  rfl

/-- A single power at the final mark lowers the dimension by that power. -/
theorem stageCappedCycle_last_dim {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (A : FiniteBorelDescendantStage C (n + 1) a b Y B) (x : C) (k : ℕ) :
    (stageCappedCycle A x (fun i => if i.val = n then k else 0)).1 =
      A.v x + a - k := by
  induction k with
  | zero =>
    dsimp only [stageCappedCycle]
    simp [List.ofFn_const]
  | succ k ih =>
    rw [stageCappedCycle_last_succ]
    change (stageCappedCycle A x (fun i => if i.val = n then k else 0)).1 - 1 = _
    rw [ih]
    omega

/-- A geometric presentation of any one reindexed class certifies the
complex orientation used for the whole finite stage. -/
theorem IsGeometricStableMapBorelStage.reindex_orientation
    {Y : SmoothProjectiveComplexVariety}
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] {n s : ℕ} {C : Type*}
    {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {A : FiniteBorelDescendantStage C n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    {f : PUnit.{1} → C}
    (h : IsGeometricStableMapBorelStage Y n β s (A.reindex f)) :
    @BorelStageComplexOrientation s A.hausdorff A.compact A.charts A.orientation := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, _, _, -, hstage⟩ := h
  exact hstage.1

/-- In a commuting square of evaluations with a proper map of moduli
stacks, the map on the homology of evaluation targets takes capped
cycles to the linear evaluation of their Chow pushforwards. This covers
both a zero pushforward and one given by another capped cycle. -/
theorem stageEvaluationCycle_map
    {C C' : Type*} {m n a b : ℕ} {Y B : TopCat}
    (A : FiniteBorelDescendantStage C m a b Y B)
    (L : FiniteBorelDescendantStage C' n a b Y B) (x : C) (y : C')
    (c : A.P ⟶ L.P) (q : StackOver.Hom (A.M x) (L.M y))
    (hq : IsProperMorphismDMStacks (A.hM x) (L.hM y) q)
    (he : ∀ (U : Scheme.{0}) (w : (A.M x).X.toSchPseudofunctor.obj ⟨op U⟩),
      ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
        (((A.ev x).left.app ⟨op U⟩).toFunctor.obj w) =
      ((L.ev y).left.app ⟨op U⟩).toFunctor.obj
        ((q.left.app ⟨op U⟩).toFunctor.obj w))
    (t : ℕ) :
    ∃ E : rationalChowGroup (L.M y).X (t : ℤ) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint L.P)) (2*t),
      (∀ (l : Fin n → ℕ) (hl : (stageCappedCycle L y l).1 = (t : ℤ)),
        E (hl ▸ (stageCappedCycle L y l).2) = stageEvaluationCycle L y l t hl) ∧
      ∀ (k : Fin m → ℕ) (hk : (stageCappedCycle A x k).1 = (t : ℤ)),
        homologyMap ℚ (2*t) (complexAnalytification.map c) (stageEvaluationCycle A x k t hk) =
          E (chowProperPushforward ℂ (t : ℤ) (A.hM x) (L.hM y) q hq
            (hk ▸ (stageCappedCycle A x k).2)) := by
  let := A.integral
  let := A.noetherian
  let := A.projective
  let := A.finiteType
  let := L.integral
  let := L.noetherian
  let := L.projective
  let := L.finiteType
  let e := (exists_addEquiv_chowGroup_schemeStack ℂ L.P.left (t : ℤ)).choose
  let cl : rationalChowGroup (schemeStack L.P.left) (t : ℤ) →ₗ[ℚ]
      Homology ℚ (TopCat.of (ComplexPoint L.P)) (2*t) :=
    (projectiveCycleClass L.P (t : ℤ)).comp
      (e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
  refine ⟨cl.comp (chowProperPushforward ℂ (t : ℤ) (L.hM y) L.hP (L.ev y) (L.proper y)),
    fun l hl => ?_, ?_⟩
  · rfl
  intro k hk
  let z : rationalChowGroup (A.M x).X (t : ℤ) := hk ▸ (stageCappedCycle A x k).2
  have hcomp := dmStackProperComposition (A.hM x) (L.hM y) L.hP q (L.ev y) hq (L.proper y)
  have hmap := homologyMap_evaluationCycle_of_map A.P L.P c (A.M x) (A.hM x) A.hP L.hP
    (A.ev x) (A.proper x) _ hcomp he t z
  refine hmap.trans ?_
  have hpush := LinearMap.congr_fun (chowProperPushforward_comp ℂ (t : ℤ)
    (A.hM x) (L.hM y) L.hP q (L.ev y) hq (L.proper y)).2 z
  exact congrArg (fun r => cl r) hpush

/-- The one-descendant string calculation in the graded Chow groups of
two finite stages. Q, S and R represent flat pullback, the section and
proper pushforward. Only the final cotangent operator is needed. -/
theorem stageCappedCycle_string
    {C C' : Type*} {n a b : ℕ} {Y B : TopCat}
    (A : FiniteBorelDescendantStage C (n + 2) a b Y B)
    (L : FiniteBorelDescendantStage C' (n + 1) a b Y B) (x : C) (y : C')
    (hd : A.v x = L.v y + 1) :
    let X := fun j => rationalChowGroup (L.M y).X j
    let W := fun j => rationalChowGroup (A.M x).X j
    let u := L.psi y (Fin.last n)
    let v := A.psi x (Fin.last (n + 1))
    let w := fun k : ℕ => stageCappedCycle A x (fun i => if i.val = n + 1 then k else 0)
    let z := fun k : ℕ => stageCappedCycle L y (fun i => if i.val = n then k else 0)
    ∀ (Q : ∀ j : ℤ, X (j - 1) →ₗ[ℚ] W j) (S : ∀ j, X j →ₗ[ℚ] W j)
      (R : ∀ j, W j →ₗ[ℚ] X j),
      (∀ j (h : (w 0).1 = j) (e : (z 0).1 = j - 1),
        (h ▸ (w 0).2 : W j) = Q j (e ▸ (z 0).2)) →
      (∀ j t, v j (Q j t) = Q (j - 1) (u (j - 1) t) + S (j - 1) t) →
      (∀ j t, v j (S j t) = 0) →
      (∀ j t, R j (Q j t) = 0) →
      (∀ j t, R j (S j t) = t) →
      (∀ j (h : (w 0).1 = j), R j (h ▸ (w 0).2) = 0) ∧
      ∀ k j (h : (w (k + 1)).1 = j) (e : (z k).1 = j),
        R j (h ▸ (w (k + 1)).2) = (e ▸ (z k).2 : X j) := by
  intro X W u v w z Q S R h0 hv hs hq hr
  have dw (k : ℕ) : (w k).1 = A.v x + a - k := stageCappedCycle_last_dim A x k
  have dz (k : ℕ) : (z k).1 = L.v y + a - k := stageCappedCycle_last_dim L y k
  have step {F : ℤ → Type 1} (f : ∀ j, F j → F (j - 1))
      (r t : Σ i, F i) (ht : t = ⟨r.1 - 1, f r.1 r.2⟩)
      (j : ℤ) (h : r.1 = j) (e : t.1 = j - 1) :
      (e ▸ t.2 : F (j - 1)) = f j (h ▸ r.2) := by
    subst t
    subst j
    rfl
  have split (k : ℕ) (j : ℤ) (h : (w (k+1)).1 = j) (e : (z k).1 = j)
      (e' : (z (k+1)).1 = j - 1) :
      (h ▸ (w (k+1)).2 : W j) = Q j (e' ▸ (z (k+1)).2) + S j (e ▸ (z k).2) := by
    suffices aux : ∀ (m : ℕ) (i : ℤ) (hw : (w m).1 = i) (hz : (z m).1 = i - 1),
        v i (hw ▸ (w m).2) = v i (Q i (hz ▸ (z m).2)) by
      obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i - 1 := ⟨j + 1, by omega⟩
      have hw : (w k).1 = i := by rw [dw]; rw [dw] at h; omega
      rw [step (F := W) (fun j => v j) (w k) (w (k+1))
            (stageCappedCycle_last_succ A x k) i hw h,
          aux k i hw e, hv, step (F := X) (fun j => u j) (z k) (z (k+1))
            (stageCappedCycle_last_succ L y k) (i-1) e e']
    intro m
    induction m with
    | zero =>
      intro i hw hz
      rw [h0 i hw hz]
    | succ m ih =>
      intro i hw hz
      obtain ⟨r, rfl⟩ : ∃ r : ℤ, i = r - 1 := ⟨i + 1, by omega⟩
      have ha : (w m).1 = r := by rw [dw]; rw [dw] at hw; omega
      have hl : (z m).1 = r - 1 := by rw [dz]; rw [dz] at hz; omega
      rw [step (F := W) (fun j => v j) (w m) (w (m+1))
            (stageCappedCycle_last_succ A x m) r ha hw,
          ih r ha hl, hv, map_add, hs, add_zero,
          step (F := X) (fun j => u j) (z m) (z (m+1))
            (stageCappedCycle_last_succ L y m) (r-1) hl hz]
  constructor
  · intro j h
    have e : (z 0).1 = j - 1 := by rw [dz]; rw [dw] at h; omega
    rw [h0 j h e, hq]
  · intro k j h e
    have e' : (z (k+1)).1 = j - 1 := by rw [dz]; rw [dz] at e; omega
    rw [split k j h e e', map_add, hq, hr, zero_add]

/-- A proper forgetful map satisfying the virtual pullback and section
identities yields both string relations on rational evaluation cycles. -/
theorem stageEvaluationCycle_string
    {C C' : Type*} {n a b : ℕ} {Y B : TopCat}
    (A : FiniteBorelDescendantStage C (n + 2) a b Y B)
    (L : FiniteBorelDescendantStage C' (n + 1) a b Y B) (x : C) (y : C')
    (c : A.P ⟶ L.P) (q : StackOver.Hom (A.M x) (L.M y))
    (hq : IsProperMorphismDMStacks (A.hM x) (L.hM y) q)
    (he : ∀ (U : Scheme.{0}) (w : (A.M x).X.toSchPseudofunctor.obj ⟨op U⟩),
      ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
        (((A.ev x).left.app ⟨op U⟩).toFunctor.obj w) =
      ((L.ev y).left.app ⟨op U⟩).toFunctor.obj
        ((q.left.app ⟨op U⟩).toFunctor.obj w))
    (hd : A.v x = L.v y + 1) :
    let X := fun j => rationalChowGroup (L.M y).X j
    let W := fun j => rationalChowGroup (A.M x).X j
    let u := L.psi y (Fin.last n)
    let v := A.psi x (Fin.last (n + 1))
    let w := fun k : ℕ => stageCappedCycle A x (fun i => if i.val = n + 1 then k else 0)
    let z := fun k : ℕ => stageCappedCycle L y (fun i => if i.val = n then k else 0)
    let R := fun j => chowProperPushforward ℂ j (A.hM x) (L.hM y) q hq
    ∀ (Q : ∀ j : ℤ, X (j - 1) →ₗ[ℚ] W j) (S : ∀ j, X j →ₗ[ℚ] W j),
      (∀ j (h : (w 0).1 = j) (e : (z 0).1 = j - 1),
        (h ▸ (w 0).2 : W j) = Q j (e ▸ (z 0).2)) →
      (∀ j t, v j (Q j t) = Q (j - 1) (u (j - 1) t) + S (j - 1) t) →
      (∀ j t, v j (S j t) = 0) →
      (∀ j t, R j (Q j t) = 0) →
      (∀ j t, R j (S j t) = t) →
      (∀ (t : ℕ) (h : (w 0).1 = (t : ℤ)),
        homologyMap ℚ (2*t) (complexAnalytification.map c)
          (stageEvaluationCycle A x (fun i => if i.val = n + 1 then 0 else 0) t h) = 0) ∧
      ∀ (k t : ℕ) (h : (w (k + 1)).1 = (t : ℤ)) (e : (z k).1 = (t : ℤ)),
        homologyMap ℚ (2*t) (complexAnalytification.map c)
          (stageEvaluationCycle A x (fun i => if i.val = n + 1 then k + 1 else 0) t h) =
          stageEvaluationCycle L y (fun i => if i.val = n then k else 0) t e := by
  intro X W u v w z R Q S h0 hv hs hq0 hr
  obtain ⟨hz, hk⟩ := stageCappedCycle_string A L x y hd Q S R h0 hv hs hq0 hr
  constructor
  · intro t h
    obtain ⟨E, -, hE⟩ := stageEvaluationCycle_map A L x y c q hq he t
    exact (hE _ h).trans ((congrArg E (hz _ h)).trans (map_zero E))
  · intro k t h e
    obtain ⟨E, hL, hA⟩ := stageEvaluationCycle_map A L x y c q hq he t
    exact (hA _ h).trans ((congrArg E (hk k _ h e)).trans (hL _ e))

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Restricting a tuple to a finite approximation preserves a leading unit. -/
theorem borelStageRestriction_cons_unit (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) {n : ℕ} (g : Fin n → BorelCohomologyRing Z ℂ) :
    (fun i : Fin (n+1) => borelStageRestriction Z s
      (Fin.cons (α := fun _ => BorelCohomologyRing Z ℂ) 1 g i)) =
      Fin.cons (α := fun _ : Fin (n+1) => OrdinaryCohomologyRing (borelApproximation Z s) ℂ) 1
        (fun i => borelStageRestriction Z s (g i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, Fin.cons_zero]
    have h := borelStageRestriction_one Z s
    erw [atStage_eq_atStageMap Z s, atStageMap_eq_borelStageRestriction] at h
    exact h
  · rw [Fin.cons_succ, Fin.cons_succ]

/-- A vanishing pushforward of the evaluation cycle after dropping the unit
implies vanishing of the polynomial value. Only nonempty fibres need testing. -/
theorem geometricBorelDescendantValue_unit_vanish_of_cycles
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (g : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (k : Fin (n + 1) → ℕ) (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y (n + 1) d (Fin.cons 1 g) k p)
    (hz : ∀ (s : ℕ) (A : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
        (n + 1) s (2*s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      (∀ x : representedStableMapNumericalFiber Y d, IsGeometricStableMapBorelStage Y (n + 1) x.val.2 s
        (A.reindex (fun _ : PUnit.{1} => x))) →
      Nonempty ↥(representedStableMapNumericalFiber Y d) →
      ∃ (Z : TopCat.{0}) (c : TopCat.of (ComplexPoint A.P) ⟶ Z)
        (b : Z ⟶ borelApproximation PUnit s) (pr : Fin n → (Z ⟶ borelApproximation (ComplexPoint Y.over) s)),
        c ≫ b = A.p ∧ (∀ i, c ≫ pr i = A.pr i.succ) ∧
        ∀ x (t : ℕ) (h : (stageCappedCycle A x k).1 = (t : ℤ)),
          homologyMap ℚ (2*t) c (stageEvaluationCycle A x k t h) = 0) :
    p = 0 := by
  classical
  obtain ⟨⟨A, mark, compat, h⟩, -⟩ := hp
  apply inj
  rw [h, map_zero]
  apply DirectSum.ext
  intro s
  rw [geometricBorelDescendantIntegral_component, DirectSum.zero_apply,
    borelStageRestriction_cons_unit]
  by_cases hx : Nonempty ↥(representedStableMapNumericalFiber Y d)
  · obtain ⟨Z, c, b, pr, hb, hpr, hc⟩ := hz s (A s) (mark s) hx
    erw [finiteBorelDescendantCoefficient_unit_vanish d _ _ _ _ (A s) c b pr hb hpr k hc,
      DirectSum.zero_apply, map_zero]
    rfl
  · let : IsEmpty ↥(representedStableMapNumericalFiber Y d) := ⟨fun x => hx ⟨x⟩⟩
    rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex, Finset.univ_eq_empty,
      Finset.sum_empty, DirectSum.zero_apply, map_zero]
    rfl

/-- At stable marking counts, lowering the final power by one after
forgetting the unit preserves the value if it preserves the capped
evaluation cycles. The dimension and orientation comparisons are automatic. -/
theorem geometricBorelDescendantValue_string_of_cycles
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (hs : ¬ (d = 0 ∧ n + 1 < 3))
    (g : Fin (n + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (k : ℕ) (p q : Polynomial ℂ) :
    let a := fun i : Fin (n + 2) => if i.val = n + 1 then k + 1 else 0
    let l := fun i : Fin (n + 1) => if i.val = n then k else 0
    IsGeometricBorelDescendantValue Y (n + 2) d (Fin.cons 1 g) a p →
    IsGeometricBorelDescendantValue Y (n + 1) d g l q →
    (∀ (s : ℕ) (A : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
        (n + 2) s (2*s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
        (L : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
        (n + 1) s (2*s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      (∀ x : representedStableMapNumericalFiber Y d, IsGeometricStableMapBorelStage Y (n + 2) x.val.2 s
        (A.reindex (fun _ : PUnit.{1} => x))) →
      (∀ x : representedStableMapNumericalFiber Y d, IsGeometricStableMapBorelStage Y (n + 1) x.val.2 s
        (L.reindex (fun _ : PUnit.{1} => x))) →
      Nonempty ↥(representedStableMapNumericalFiber Y d) →
      ∃ c : TopCat.of (ComplexPoint A.P) ⟶ TopCat.of (ComplexPoint L.P),
        c ≫ L.p = A.p ∧ (∀ i, c ≫ L.pr i = A.pr i.succ) ∧
        ∀ x (t : ℕ) (h : (stageCappedCycle A x a).1 = (t : ℤ))
          (h' : (stageCappedCycle L x l).1 = (t : ℤ)),
          homologyMap ℚ (2*t) c (stageEvaluationCycle A x a t h) =
            stageEvaluationCycle L x l t h') → p = q := by
  classical
  intro a l hp hq hz
  obtain ⟨⟨A, ma, ca, ha⟩, -⟩ := hp
  obtain ⟨⟨L, ml, cl, hl⟩, -⟩ := hq
  apply inj
  rw [ha, hl]
  apply DirectSum.ext
  intro s
  rw [geometricBorelDescendantIntegral_component, geometricBorelDescendantIntegral_component,
    borelStageRestriction_cons_unit]
  by_cases hx : Nonempty ↥(representedStableMapNumericalFiber Y d)
  · obtain ⟨c, hb, hpr, hc⟩ := hz s (A s) (L s) (ma s) (ml s) hx
    obtain ⟨x₀⟩ := hx
    have hd (x : representedStableMapNumericalFiber Y d) :
        (stageCappedCycle (A s) x a).1 = (stageCappedCycle (L s) x l).1 := by
      have hA := (ma s x).v_eq PUnit.unit
      have hL := (ml s x).v_eq PUnit.unit
      rw [FiniteBorelDescendantStage.reindex_v, gwVirtualDimension_succ Y (n + 1)] at hA
      rw [FiniteBorelDescendantStage.reindex_v] at hL
      dsimp only [a, l]
      rw [stageCappedCycle_last_dim, stageCappedCycle_last_dim, hA, hL]
      omega
    erw [finiteBorelDescendantCoefficient_string d _ _ _ _ (A s) (L s)
      (ma s x₀).reindex_orientation (ml s x₀).reindex_orientation hs c hb hpr a l hd
      (fun x t h => hc x t ((hd x).trans h) h)]
  · let : IsEmpty ↥(representedStableMapNumericalFiber Y d) := ⟨fun x => hx ⟨x⟩⟩
    rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex,
      finiteBorelDescendantCoefficient_eq_sum_singleton_reindex, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.sum_empty]

end HodgeAtoms
