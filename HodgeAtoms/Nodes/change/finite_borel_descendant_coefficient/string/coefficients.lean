module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.string
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.psi_zero.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.zero_class.api
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- The leading unit gives zero if the capped cycles push to zero on
forgetting that factor. This includes the unstable convention. -/
theorem finiteBorelDescendantCoefficient_unit_vanish
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop) (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B Z : TopCat} {a b : ℕ} (A : FiniteBorelDescendantStage classes (n + 1) a b Y B)
    (c : TopCat.of (ComplexPoint A.P) ⟶ Z) (p : Z ⟶ B) (pr : Fin n → (Z ⟶ Y))
    (hp : c ≫ p = A.p) (hpr : ∀ i : Fin n, c ≫ pr i = A.pr i.succ)
    (k : Fin (n + 1) → ℕ)
    (hz : ∀ x (t : ℕ) (h : (stageCappedCycle A x k).1 = (t : ℤ)),
      homologyMap ℚ (2 * t) c (stageEvaluationCycle A x k t h) = 0)
    (g : Fin n → OrdinaryCohomologyRing Y ℂ) :
    finiteBorelDescendantCoefficient d classes numerical represented support A (Fin.cons 1 g) k =
      0 := by
  classical
  letI := A.hausdorff
  letI := A.charts
  letI := A.compact
  by_cases hs : d = 0 ∧ n + 1 < 3
  · exact finiteBorelDescendantCoefficient_eq_zero_of_unstable d classes numerical represented
      support A _ k hs
  rw [finiteBorelDescendantCoefficient_eq_sum_cycles d classes numerical represented support
    A _ k hs (fun x => (stageCappedCycle A x k).1) (fun _ => rfl)]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · erw [virtualBorelPushforward_cons_unit b _ A.orientation c p A.p hp _ n pr A.pr hpr g,
      hz, qToCHomology_zero, virtualBorelPushforward_zero_class]
  · rfl

/-- The finite-stage string identity follows from the pushforward relation
on capped evaluation cycles. The two stages may use different complex
orientation charts. -/
theorem finiteBorelDescendantCoefficient_string
    {D β : Type*} [Zero D] {n s : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop) (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y : TopCat} (A : FiniteBorelDescendantStage classes (n + 1) s (2*s) Y
      (borelApproximation PUnit s))
    (L : FiniteBorelDescendantStage classes n s (2*s) Y (borelApproximation PUnit s))
    (hoA : @BorelStageComplexOrientation s A.hausdorff A.compact A.charts A.orientation)
    (hoL : @BorelStageComplexOrientation s L.hausdorff L.compact L.charts L.orientation)
    (hs : ¬ (d = 0 ∧ n < 3))
    (c : TopCat.of (ComplexPoint A.P) ⟶ TopCat.of (ComplexPoint L.P))
    (hp : c ≫ L.p = A.p) (hpr : ∀ i : Fin n, c ≫ L.pr i = A.pr i.succ)
    (k : Fin (n + 1) → ℕ) (l : Fin n → ℕ)
    (hd : ∀ x, (stageCappedCycle A x k).1 = (stageCappedCycle L x l).1)
    (hz : ∀ x (t : ℕ) (h : (stageCappedCycle L x l).1 = (t : ℤ)),
      homologyMap ℚ (2 * t) c (stageEvaluationCycle A x k t ((hd x).trans h)) =
        stageEvaluationCycle L x l t h)
    (g : Fin n → OrdinaryCohomologyRing Y ℂ) :
    finiteBorelDescendantCoefficient d classes numerical represented support A (Fin.cons 1 g) k =
      finiteBorelDescendantCoefficient d classes numerical represented support L g l := by
  classical
  letI := A.hausdorff
  letI := A.charts
  letI := A.compact
  have hs' : ¬ (d = 0 ∧ n + 1 < 3) := fun h => hs ⟨h.1, by omega⟩
  rw [finiteBorelDescendantCoefficient_eq_sum_cycles d classes numerical represented support
      A _ k hs' _ hd,
    finiteBorelDescendantCoefficient_eq_sum_cycles d classes numerical represented support
      L g l hs (fun x => (stageCappedCycle L x l).1) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · erw [virtualBorelPushforward_cons_unit (2*s) _ A.orientation c L.p A.p hp _ n L.pr A.pr hpr g,
      hz]
    exact virtualBorelPushforward_borelStageComplexOrientation_eq ℂ s _ A.charts L.charts
      A.orientation L.orientation hoA hoL L.p _ _
  · rfl

end HodgeAtoms
