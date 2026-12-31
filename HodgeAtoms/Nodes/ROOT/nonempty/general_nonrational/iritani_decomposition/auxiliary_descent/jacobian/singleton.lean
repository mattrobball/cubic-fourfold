module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.origin_jets.coefficient

public section

open scoped Classical
namespace HodgeAtoms

/-- The singleton monomial in a selected bulk variable pulls back to the
corresponding singleton, for either parity of the variable. -/
theorem iritaniJacobianSingleton {K : Type} [Fintype K]
    (d : {a : ℕ // 0 < a} → ℕ) (j : K → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (β : K) :
    let mb : ({k // Even (d k)} →₀ ℕ) × Finset {k // Odd (d k)} :=
      if h : Even (d (j β)) then (Finsupp.single ⟨j β, h⟩ 1, ∅)
      else (0, {⟨j β, Nat.not_even_iff_odd.mp h⟩})
    let exponent (k : {a : ℕ // 0 < a}) : ℕ :=
      if h : Even (d k) then mb.1 ⟨k, h⟩
      else if h' : Odd (d k) then if ⟨k, h'⟩ ∈ mb.2 then 1 else 0 else 0
    (∀ k, exponent k ≠ 0 → k ∈ Set.range j) ∧
      Finsupp.onFinset Finset.univ (fun i => exponent (j i)) (by simp) =
        Finsupp.single β 1 := by
  intro mb exponent
  have h (k) : exponent k = if j β = k then 1 else 0 := by
    by_cases hk : j β = k
    · subst k
      by_cases he : Even (d (j β))
      · simp [exponent, mb, he]
      · simp [exponent, mb, he, Nat.not_even_iff_odd.mp he]
    · have hv : (j β).val ≠ k.val := fun e => hk (Subtype.ext e)
      have hv' := Ne.symm hv
      by_cases he : Even (d (j β)) <;> by_cases he' : Even (d k) <;>
        simp [exponent, mb, he, he', Finsupp.single_apply, Subtype.ext_iff, hv, hv']
  constructor
  · intro k hk
    by_cases he : j β = k
    · exact ⟨β, he⟩
    · exact (hk ((h k).trans (ite_eq_right he))).elim
  · ext i
    rw [Finsupp.onFinset_apply, h, Finsupp.single_apply]
    simp only [hj.eq_iff]

end HodgeAtoms
