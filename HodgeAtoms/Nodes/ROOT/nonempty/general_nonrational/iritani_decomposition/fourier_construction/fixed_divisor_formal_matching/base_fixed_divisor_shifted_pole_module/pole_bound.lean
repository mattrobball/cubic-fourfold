module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Setting all excluded denominators to zero enforces the support condition. -/
theorem fixedDivisorBorelPartialFractions_bound_iff (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (D : ℕ+ → LocalizedBorelLoopCohomology F ℂ) (k : ℕ) v,
      FixedDivisorBorelPartialFractions F (fun j => if (j : ℕ) ≤ k then D j else 0) v ↔
      ∃ p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
        ∀ j ∈ c.support, (j : ℕ) ≤ k := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro D k v
  let E : ℕ+ → LocalizedBorelLoopCohomology F ℂ := fun j => if (j : ℕ) ≤ k then D j else 0
  have transport (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (c : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
      (hc : ∀ j ∈ c.support, (j : ℕ) ≤ k) :
      FixedDivisorBorelPartialFractionPresentation F E v p c ↔
      FixedDivisorBorelPartialFractionPresentation F D v p c := by
    have he (j : ℕ+) (hj : j ∈ c.support) : E j = D j := ite_eq_left (hc j hj)
    rw [fixedDivisorBorelPartialFractionPresentation_def F,
      fixedDivisorBorelPartialFractionPresentation_def F]
    apply and_congr
    · exact forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]
    · have hs : c.sum (fun j b => fixedDivisorBorelLaurentEvaluation F b * Ring.inverse (E j)) =
          c.sum (fun j b => fixedDivisorBorelLaurentEvaluation F b * Ring.inverse (D j)) :=
        Finsupp.sum_congr fun j hj => by rw [he j hj]
      rw [hs]
  rw [fixedDivisorBorelPartialFractions_apply F]
  constructor
  · rintro ⟨p, c, hp⟩
    rcases subsingleton_or_nontrivial (LocalizedBorelLoopCohomology F ℂ) with h | h
    · refine ⟨0, 0, ?_, by simp⟩
      rw [fixedDivisorBorelPartialFractionPresentation_def F]
      exact ⟨by simp, Subsingleton.elim _ _⟩
    have hc : ∀ j ∈ c.support, (j : ℕ) ≤ k := by
      rw [fixedDivisorBorelPartialFractionPresentation_def F] at hp
      intro j hj
      by_contra hn
      have hu := hp.1 j hj
      rw [ite_eq_right hn] at hu
      exact not_isUnit_zero hu
    exact ⟨p, c, (transport p c hc).mp hp, hc⟩
  · rintro ⟨p, c, hp, hc⟩
    exact ⟨p, c, (transport p c hc).mpr hp⟩

end HodgeAtoms
