module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import Mathlib.Algebra.Order.Antidiag.Prod

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

universe u

/-- The finite decompositions of an effective numerical degree. Both summands
belong to the finite ample-energy sublevel of the total degree. -/
@[blueprint "effective_curve_antidiagonal"]
def effectiveCurveAntidiagonal {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProper f] (ω : AmpleRealDivisorClass Y) :
    Finset.HasAntidiagonal (effectiveNumericalCurveClasses f) := by
  classical
  let ofEnergy {D : Type u} [AddCommMonoid D] (E : D →+ ℝ)
      (pos : ∀ x : D, x ≠ 0 → 0 < E x) (finite : ∀ B : ℝ, {x : D | E x < B}.Finite) :
      Finset.HasAntidiagonal D := by
    let bound (d : D) := (finite (E d + 1)).toFinset
    have nonneg (x : D) : 0 ≤ E x := by
      by_cases hx : x = 0
      · simp [hx]
      · exact (pos x hx).le
    refine { antidiagonal := fun d => ((bound d) ×ˢ (bound d)).filter (fun ab => ab.1 + ab.2 = d)
             mem_antidiagonal := ?_ }
    intro d ab
    rw [Finset.mem_filter]
    refine ⟨And.right, fun eqn => ⟨Finset.mem_product.mpr ?_, eqn⟩⟩
    have sum : E ab.1 + E ab.2 = E d := (E.map_add _ _).symm.trans (congrArg E eqn)
    have h₁ := nonneg ab.1
    have h₂ := nonneg ab.2
    simp only [bound, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    change E ab.1 < E d + 1 ∧ E ab.2 < E d + 1
    constructor <;> linarith
  let e := (ampleCurveEnergy f ω).comp (effectiveNumericalCurveClasses f).subtype
  have h := private_decl% (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite f ω)
  exact ofEnergy e h.1 h.2

end HodgeAtoms
