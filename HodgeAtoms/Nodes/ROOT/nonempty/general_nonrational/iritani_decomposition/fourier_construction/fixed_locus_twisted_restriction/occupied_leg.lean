module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.raw_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg.api

public noncomputable section
namespace HodgeAtoms
open scoped Classical

local notation "Laur" => LaurentPolynomial ℂ

/-- A stable arm is indexed by a represented class and a moving component
hitting the chosen target. Vanishing off the target is needed only after
the signed contraction, not separately for every ambient label. -/
theorem bigJFixed_occupied_leg {Γ ν : Type} [AddCommMonoid Γ] {N : ℕ}
    (δ : Fin N → ℕ) (src dual : Fin N → ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (t : ℕ) (w : Fin m → Fin N)
    (stable : d ≠ 0 ∨ 3 ≤ m + 1)
    {B : Type} [Fintype B] {C : B → Type} [∀ b, Fintype (C b)]
    (nil hit : ∀ b, C b → Prop) (H : ∀ b, C b → Fin N → Laur)
    (hD : ∀ l, D m d (Fin.snoc (α := fun _ => Fin N) w l) k t =
      ∑ b, ∑ c, if nil b c then 0 else H b c l)
    (r : ν) (P : (Σ b, {c : C b // ¬ nil b c ∧ hit b c}) → Laur)
    (off : ∀ b c, ¬ nil b c → ¬ hit b c →
      ∑ l, (-1 : Laur)^δ l * H b c l * dual l r = 0)
    (onHit : ∀ b c (h : ¬ nil b c ∧ hit b c),
      ∑ l, (-1 : Laur)^δ l * H b c l * dual l r = P ⟨b, c, h⟩) :
    bigJFixed_leg δ src dual D m d k t w r = ∑ x, (-1 : Laur)^(t+1) * P x := by
  have n₁ : ¬ (m = 1 ∧ d = 0) := by rintro ⟨rfl,rfl⟩; simp at stable
  have n₀ : ¬ (m = 0 ∧ d = 0) := by rintro ⟨rfl,rfl⟩; simp at stable
  rw [bigJFixed_leg_def, dite_eq_right n₁, ite_eq_right n₀, ← Finset.mul_sum]
  congr 1
  simp only [hD, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, ← Fintype.sum_subtype_add_sum_subtype (fun c => ¬ nil b c ∧ hit b c)]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [ite_eq_right c.property.1]
    exact onHit b c.val c.property
  · refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hn : nil b c.val
    · simp [hn]
    · simp only [ite_eq_right hn]
      exact off b c.val hn fun hh => c.property ⟨hn, hh⟩

end HodgeAtoms
