module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.twist_series
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- A series is homogeneous of weight `r` for an additive weight on the exponents if every exponent
with nonzero coefficient has weight `r`. -/
def TwistSeries.HasWeight {G : Type*} [AddCommMonoid G] {T : TwistData G} (ω : G →+ ℤ) (r : ℤ)
    (f : TwistSeries T) : Prop :=
  ∀ s, f.coeff s ≠ 0 → ω s = r

theorem TwistSeries.hasWeight_iff {G : Type*} [AddCommMonoid G] {T : TwistData G} (ω : G →+ ℤ)
    (r : ℤ) (f : TwistSeries T) : f.HasWeight ω r ↔ ∀ s, f.coeff s ≠ 0 → ω s = r := by
  rfl

theorem TwistSeries.HasWeight.mul {G : Type*} [AddCommMonoid G] {T : TwistData G} {ω : G →+ ℤ}
    {r r' : ℤ} {f g : TwistSeries T} (hf : f.HasWeight ω r) (hg : g.HasWeight ω r') :
    (f * g).HasWeight ω (r + r') := by
  intro s hs
  obtain ⟨p, hp, h1, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ s hs
  obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hp
  rw [← h3, map_add, hf _ h1, hg _ h2]

/-- The weight of a monomial in homogeneous series is the sum of the weights of its letters. -/
theorem TwistSeries.HasWeight.superMonomial {G I : Type*} [AddCommMonoid G] {T : TwistData G}
    [LinearOrder I] {ω : G →+ ℤ} (r : I → ℤ) (x : I → TwistSeries T)
    (hx : ∀ i, (x i).HasWeight ω (r i)) (P : I →₀ ℕ) :
    (HodgeAtoms.superMonomial x P).HasWeight ω (P.sum fun i n => (n : ℤ) * r i) := by
  induction P using superMonomial_induction with
  | h0 =>
    intro s hs
    rw [superMonomial_zero, TwistSeries.coeff_one] at hs
    have h0 : s = 0 := by
      by_contra h0
      exact hs (if_neg h0)
    rw [h0, map_zero, Finsupp.sum_zero_index]
  | h1 P i hi ih =>
    rw [superMonomial_add_single_of_le x P i hi, Finsupp.sum_add_index' (by intro; simp)
      (by intro i a b; push_cast; ring), Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul,
      add_comm]
    exact (hx i).mul ih

end HodgeAtoms
