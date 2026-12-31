module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- Write a stable coefficient as integrations against the capped evaluation
cycles, indexed by any expression for their dimensions. -/
theorem finiteBorelDescendantCoefficient_eq_sum_cycles
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop) (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (A : FiniteBorelDescendantStage classes n a b Y B)
    (g : Fin n → OrdinaryCohomologyRing Y ℂ) (k : Fin n → ℕ)
    (hs : ¬ (d = 0 ∧ n < 3)) (r : classes → ℤ)
    (hr : ∀ x, (stageCappedCycle A x k).1 = r x) :
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    finiteBorelDescendantCoefficient d classes numerical represented support A g k =
      ∑ x : classes, if h : 0 ≤ r x then
        virtualBorelPushforward ℂ b (2 * (r x).toNat) A.orientation A.p
          (qToCHomology _ _ (stageEvaluationCycle A x k (r x).toNat
            ((hr x).trans (Int.toNat_of_nonneg h).symm)))
          (externalCupProduct ℂ n A.pr g)
      else 0 := by
  classical
  have he : (fun x => (stageCappedCycle A x k).1) = r := funext hr
  subst r
  dsimp only
  unfold finiteBorelDescendantCoefficient
  rw [if_neg hs]
  rfl

end HodgeAtoms
