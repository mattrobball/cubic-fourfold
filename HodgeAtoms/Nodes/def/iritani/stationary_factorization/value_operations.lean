module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {G I D V : Type*} [AddCommMonoid G] {T : TwistData G}
    [LinearOrder I] [AddCommGroup V] [Module ℂ V]
    {rk : G →+ ℤ} {E : D → TwistSeries T} {x : I → TwistSeries T}
    {w : ℕ → I → TwistSeries T}

omit [LinearOrder I] in
/-- The finiteness conditions pass to a change of exponents which does not lower the rank. -/
theorem TwistFinite.push (h : TwistFinite rk E x w) (Φ : TwistKernel T T)
    (hΦ : ∀ p q, p ∈ T.K → Φ.ker p q ≠ 0 → rk p ≤ rk q) :
    TwistFinite rk (fun d => Φ.hom (E d)) (fun i => Φ.hom (x i)) (fun k t => Φ.hom (w k t)) := by
  have hne : ∀ (f : TwistSeries T) g, (Φ.hom f).coeff g ≠ 0 →
      ∃ p ∈ Φ.src g, p ∈ T.K ∧ Φ.ker p g ≠ 0 ∧ f.coeff p ≠ 0 := by
    intro f g hg
    have hgK : g ∈ T.K ∧ T.good g := by
      by_contra h1
      exact hg (TwistSeries.coeff_eq_zero _ g h1)
    rw [Φ.hom_coeff f hgK] at hg
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    refine ⟨p, hp, ?_, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
    by_contra h1
    exact right_ne_zero_of_mul hne (f.coeff_eq_zero p fun h2 => h1 h2.1)
  refine ⟨h.nonneg, fun g => ?_, fun i g hg => ?_, fun g => ?_⟩
  · refine ((Φ.src g).finite_toSet.biUnion fun p _ => h.finite_E p).subset fun d hd => ?_
    obtain ⟨p, hp, -, -, h1⟩ := hne (E d) g hd
    exact Set.mem_biUnion (Finset.mem_coe.mpr hp) h1
  · obtain ⟨p, -, hpK, h1, h2⟩ := hne (x i) g hg
    exact (h.pos_x i p h2).trans_le (hΦ p g hpK h1)
  · choose M hM using h.bound_w
    refine ⟨(Φ.src g).sup M, fun k hk t => ?_⟩
    by_contra h0
    obtain ⟨p, hp, -, -, h1⟩ := hne (w k t) g h0
    exact h1 (hM p k ((Finset.le_sup hp).trans hk) t)

omit [LinearOrder I] in
/-- The finiteness conditions pass to the product of the input with a series. -/
theorem TwistFinite.mul_right (h : TwistFinite rk E x w) (f : TwistSeries T) :
    TwistFinite rk E x (fun k t => w k t * f) := by
  refine ⟨h.nonneg, h.finite_E, h.pos_x, fun g => ?_⟩
  choose M hM using h.bound_w
  refine ⟨(T.anti g).sup fun p => M p.1, fun k hk t => ?_⟩
  by_contra h0
  obtain ⟨p, hp, h1, -⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ g h0
  exact h1 (hM p.1 k ((Finset.le_sup (f := fun p : G × G => M p.1) hp).trans hk) t)

/-- The finiteness conditions pass to a shift of one coordinate by a series of positive rank. -/
theorem TwistFinite.update_add (h : TwistFinite rk E x w) (i₀ : I) (η : TwistSeries T)
    (hη : ∀ g, η.coeff g ≠ 0 → 0 < rk g) :
    TwistFinite rk E (Function.update x i₀ (x i₀ + η)) w := by
  refine ⟨h.nonneg, h.finite_E, fun i g hg => ?_, h.bound_w⟩
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, TwistSeries.coeff_add] at hg
    by_cases h1 : (x i).coeff g = 0
    · rw [h1, zero_add] at hg
      exact hη g hg
    · exact h.pos_x i g h1
  · rw [Function.update_of_ne hi] at hg
    exact h.pos_x i g hg

/-- Multiplying the input by a central series multiplies the value by that series. -/
theorem twistValue_mul_right [Finite I] (h : TwistFinite rk E x w)
    (S : I → D × (I →₀ ℕ) → ℕ → V) (f : TwistSeries T) (hf : ∀ s : TwistSeries T, s * f = f * s)
    (n : ℤ) {g : G} (hg : g ∈ T.K ∧ T.good g) :
    twistValue E S x (fun k t => w k t * f) n g =
      ∑ p ∈ T.anti g, (T.sgn p.1 p.2 * f.coeff p.2) • twistValue E S x w n p.1 := by
  choose F hF using h.exists_finset_coeff
  let F' := (T.anti g).biUnion fun p => F p.1
  have hF' : ∀ p ∈ T.anti g, ∀ q ∉ F',
      (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff p.1 = 0 := fun p hp q hq =>
    hF p.1 q fun h1 => hq (Finset.mem_biUnion.mpr ⟨p, hp, h1⟩)
  have hco : ∀ q : (D × (I →₀ ℕ)) × (ℕ × I),
      (E q.1.1 * (w q.2.1 q.2.2 * f) * superMonomial x q.1.2).coeff g =
        ∑ p ∈ T.anti g, T.sgn p.1 p.2 *
          (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff p.1 * f.coeff p.2 := by
    intro q
    have h1 : E q.1.1 * (w q.2.1 q.2.2 * f) * superMonomial x q.1.2 =
        E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2 * f := by
      rw [← mul_assoc, mul_assoc _ f, ← hf, ← mul_assoc]
    rw [h1, TwistSeries.coeff_mul _ _ hg]
  rw [twistValue_eq_sum E S x (fun k t => w k t * f) n g F' fun q hq => by
    rw [hco q]
    exact Finset.sum_eq_zero fun p hp => by rw [hF' p hp q hq, mul_zero, zero_mul]]
  have step : ∀ p ∈ T.anti g, (T.sgn p.1 p.2 * f.coeff p.2) • twistValue E S x w n p.1 =
      ∑ q ∈ F', (T.sgn p.1 p.2 * f.coeff p.2) •
        (if n ≤ (q.2.1 : ℤ) then
          (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff p.1 •
            S q.2.2 q.1 (((q.2.1 : ℤ) - n).toNat) else 0) := by
    intro p hp
    rw [twistValue_eq_sum E S x w n p.1 F' (hF' p hp), Finset.smul_sum]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hn : n ≤ (q.2.1 : ℤ)
  · rw [ite_eq_left hn, hco q, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_left hn, smul_smul]
    congr 1
    ring
  · rw [ite_eq_right hn]
    exact (Finset.sum_eq_zero fun p _ => by rw [ite_eq_right hn, smul_zero]).symm

end

end HodgeAtoms
