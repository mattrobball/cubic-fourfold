module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.integration
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_scalar.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.change_of_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

attribute [local instance] Classical.propDecidable

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The virtual cycle of one class at a finite Borel descendant stage, capped by the
cotangent powers `k`. -/
noncomputable def stageCappedCycle
    {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (c : C) (k : Fin n → ℕ) :
    Σ r : ℤ, rationalChowGroup (D.M c).X r :=
  letI := D.hausdorff
  letI := D.charts
  letI := D.compact
  letI := D.integral
  letI := D.noetherian
  letI := D.projective
  letI := D.finiteType
  let vir := (Equiv.ofBijective _ (D.homotopy c)).symm (D.cone c)
  ((List.ofFn fun u : Fin n => List.replicate (k u) u).flatten.foldl
    (fun (cycle : Σ r : ℤ, rationalChowGroup (D.M c).X r) u =>
      ⟨cycle.1 - 1, D.psi c u cycle.1 cycle.2⟩)
    ⟨D.v c + a, vir⟩)

/-- The evaluation cycle in the stage target obtained from the capped virtual cycle of one
class at a finite Borel descendant stage. -/
noncomputable def stageEvaluationCycle
    {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (c : C) (k : Fin n → ℕ) (t : ℕ)
    (ht : (stageCappedCycle D c k).1 = (t : ℤ)) :
    Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) :=
  letI := D.hausdorff
  letI := D.charts
  letI := D.compact
  letI := D.integral
  letI := D.noetherian
  letI := D.projective
  letI := D.finiteType
  let e := (exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose
  projectiveCycleClass D.P (t : ℤ)
    ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
      (chowProperPushforward ℂ (t : ℤ) (D.hM c) D.hP (D.ev c) (D.proper c)
        (ht ▸ (stageCappedCycle D c k).2)))

/-- The capped virtual cycle is unchanged when the vector of cotangent powers is replaced by an
equal vector. -/
theorem stageCappedCycle_congr_powers
    {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (c : C) {k k' : Fin n → ℕ} (hk : k = k') :
    stageCappedCycle D c k = stageCappedCycle D c k' := by
  cases hk
  rfl

/-- The evaluation cycle obtained from the capped virtual cycle is unchanged when the vector of
cotangent powers is replaced by an equal vector. -/
theorem stageEvaluationCycle_congr_powers
    {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (c : C) {k k' : Fin n → ℕ} (hk : k = k')
    (t : ℕ) (ht : (stageCappedCycle D c k).1 = (t : ℤ))
    (ht' : (stageCappedCycle D c k').1 = (t : ℤ)) :
    stageEvaluationCycle D c k t ht = stageEvaluationCycle D c k' t ht' := by
  cases hk
  rfl

/-- Integrating a permuted homogeneous insertion tuple against a self-map invariant cycle
multiplies the finite-stage virtual pushforward by the Koszul sign of the permutation. -/
theorem virtualBorelPushforward_perm_of_self_map
    {X Y : TopCat.{0}} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (c : X ⟶ X) (p : X ⟶ TopCat.of B) (hp : c ≫ p = p)
    (z : Homology ℚ X v) (hz : homologyMap ℚ v c z = z)
    (n : ℕ) (pr : Fin n → (X ⟶ Y)) (σ : Equiv.Perm (Fin n))
    (r : Fin n → ℕ)
    (u : ∀ t : Fin n, ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r t)))
    (hpr : ∀ t, c ≫ pr t = pr (σ t)) :
    virtualBorelPushforward ℂ b v orientation p (qToCHomology X v z)
        (externalCupProduct ℂ n pr
          (fun t => DirectSum.of
            (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
            (r (σ t)) (u (σ t)))) =
      (((bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) : ℂ) •
        virtualBorelPushforward ℂ b v orientation p (qToCHomology X v z)
          (externalCupProduct ℂ n pr
            (fun t => DirectSum.of
              (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
              (r t) (u t)))) := by
  classical
  let α :=
    externalCupProduct ℂ n pr
      (fun t => DirectSum.of
        (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
        (r t) (u t))
  have hself := virtualBorelPushforward_self_map b v orientation c p hp z hz n pr
    (fun t => DirectSum.of
      (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
      (r (σ t)) (u (σ t)))
  rw [hself]
  have hpr' : (fun t => c ≫ pr t) = fun t => pr (σ t) := funext hpr
  rw [hpr']
  have hperm := externalCupProduct_perm_koszul ℂ n pr r u σ
  change virtualBorelPushforward ℂ b v orientation p (qToCHomology X v z)
      (externalCupProduct ℂ n (fun t => pr (σ t))
        (fun t => DirectSum.of
          (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
          (r (σ t)) (u (σ t)))) = _
  rw [hperm]
  have hcast : (((bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) : ℂ) • α) =
      (bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) • α :=
    Int.cast_smul_eq_zsmul (R := ℂ) (bulkKoszulSign (fun t => (r t : ℤ)) σ) α
  rw [← hcast]
  exact virtualBorelPushforward_smul ℂ b v orientation p (qToCHomology X v z)
    (((bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) : ℂ)) α

/-- A finite-stage descendant coefficient of homogeneous insertions is multiplied by the Koszul
sign of a permutation when the insertions are permuted and the self-map of the stage target
fixes the capped evaluation cycles. -/
theorem finiteBorelDescendantCoefficient_perm_of_self_map
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop) (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (r : Fin n → ℕ)
    (u : ∀ t : Fin n, ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r t)))
    (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (c : classes → (stage.P ⟶ stage.P))
    (hp : ∀ x : classes, complexAnalytification.map (c x) ≫ stage.p = stage.p)
    (hpr : ∀ x : classes, ∀ t : Fin n,
      complexAnalytification.map (c x) ≫ stage.pr t = stage.pr (σ t))
    (hz : ∀ (x : classes) (t : ℕ)
      (ht : (stageCappedCycle stage x k).1 = (t : ℤ)),
      homologyMap ℚ (2 * t) (complexAnalytification.map (c x))
        (stageEvaluationCycle stage x k t ht) = stageEvaluationCycle stage x k t ht) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage
        (fun t => DirectSum.of
          (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
          (r (σ t)) (u (σ t))) k =
      (((bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) : ℂ) •
        finiteBorelDescendantCoefficient d classes numerical represented support stage
          (fun t => DirectSum.of
            (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
            (r t) (u t)) k) := by
  classical
  letI := stage.hausdorff
  letI := stage.charts
  letI := stage.compact
  letI := stage.integral
  letI := stage.noetherian
  letI := stage.projective
  letI := stage.finiteType
  unfold finiteBorelDescendantCoefficient
  by_cases h0 : d = 0 ∧ n < 3
  · rw [ite_eq_left h0, ite_eq_left h0, smul_zero]
  · rw [ite_eq_right h0, ite_eq_right h0]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    split_ifs with ht
    · let t : ℕ := (stageCappedCycle stage x k).1.toNat
      have htcap : (stageCappedCycle stage x k).1 = (t : ℤ) := by
        simpa only [t, stageCappedCycle] using (Int.toNat_of_nonneg ht).symm
      show virtualBorelPushforward ℂ b (2 * t) stage.orientation stage.p
          (qToCHomology (TopCat.of (ComplexPoint stage.P)) (2 * t)
            (stageEvaluationCycle stage x k t htcap))
          (externalCupProduct ℂ n stage.pr
            (fun s => DirectSum.of
              (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
              (r (σ s)) (u (σ s)))) =
        (((bulkKoszulSign (fun s => (r s : ℤ)) σ : ℤ) : ℂ) •
          virtualBorelPushforward ℂ b (2 * t) stage.orientation stage.p
            (qToCHomology (TopCat.of (ComplexPoint stage.P)) (2 * t)
              (stageEvaluationCycle stage x k t htcap))
            (externalCupProduct ℂ n stage.pr
              (fun s => DirectSum.of
                (fun q => ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
                (r s) (u s))))
      exact virtualBorelPushforward_perm_of_self_map b (2 * t) stage.orientation
        (complexAnalytification.map (c x)) stage.p (hp x)
        (stageEvaluationCycle stage x k t htcap) (hz x t htcap)
        n stage.pr σ r u (hpr x)
    · simp

end HodgeAtoms
