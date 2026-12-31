module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.twist_hom
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.NatAntidiagonal

public section

namespace HodgeAtoms

open scoped Classical in
/-- Translation by an even monomial acts on an integral power κ by the generalized
binomial coefficients. The antidiagonal already bounds the possible sources. -/
theorem TwistKernel.exists_binomial {G : Type*} [AddCommMonoid G] (T : TwistData G)
    (s : G) (hs : s ∈ T.K) (σ : G →+ ℕ) (hσ : σ s = 1) (κ : G →+ ℤ)
    (hl : ∀ p, T.sgn s p = 1) (hr : ∀ p, T.sgn p s = 1) :
    ∃ Φ : TwistKernel T T,
      (∀ p q, Φ.ker p q = if p + (σ q - σ p) • s = q then
        ((Ring.choose (κ p) (σ q - σ p) : ℤ) : ℂ) else 0) ∧
      ∀ q, Φ.src q = (T.anti q).image Prod.fst := by
  let k (p q : G) : ℂ := if p + (σ q - σ p) • s = q then
    ((Ring.choose (κ p) (σ q - σ p) : ℤ) : ℂ) else 0
  have shift (p : G) (a : ℕ) : σ (p + a • s) - σ p = a := by
    rw [map_add, map_nsmul, hσ, smul_eq_mul, mul_one, Nat.add_sub_cancel_left]
  have nz {p q : G} (h : k p q ≠ 0) : p + (σ q - σ p) • s = q := by
    by_contra he
    exact h (ite_eq_right he)
  refine ⟨{ ker := k, src := fun q => (T.anti q).image Prod.fst,
            mem_src := ?_, ker_zero := ?_, ker_add := ?_ }, fun _ _ => rfl, fun _ => rfl⟩
  · intro p q hp _ _ _ hk
    exact Finset.mem_image.mpr ⟨(p, (σ q - σ p) • s),
      (T.mem_anti _ _).mpr ⟨hp, T.K.nsmul_mem hs _, nz hk⟩, rfl⟩
  · intro q _ _
    by_cases hq : q = 0
    · subst q
      simp [k]
    rw [ite_eq_right hq]
    by_contra h
    have he := nz h
    have hn : σ q - σ 0 ≠ 0 := by
      intro hz
      rw [hz, zero_nsmul, add_zero] at he
      exact hq he.symm
    apply h
    dsimp only [k]
    rw [ite_eq_left he, map_zero κ,
      Ring.choose_zero_ite, ite_eq_right hn, Int.cast_zero]
  · intro p r q hp hr' _ _ _ hg
    let n := σ q - σ (p+r)
    let e (ij : ℕ × ℕ) := (p + ij.1 • s, r + ij.2 • s)
    let b (xy : G × G) := (σ xy.1 - σ p, σ xy.2 - σ r)
    have left : Function.LeftInverse b e := fun ij => Prod.ext (shift p ij.1) (shift r ij.2)
    have total (ij : ℕ × ℕ) : (e ij).1 + (e ij).2 = p+r + (ij.1 + ij.2) • s := by
      rw [add_nsmul]
      exact add_add_add_comm _ _ _ _
    have back (xy : G × G) (hxy : xy ∈ T.anti q)
        (hx : k p xy.1 ≠ 0) (hy : k r xy.2 ≠ 0) :
        e (b xy) = xy ∧ b xy ∈ Finset.HasAntidiagonal.antidiagonal n ∧ p+r + n • s = q := by
      have he : e (b xy) = xy := Prod.ext (nz hx) (nz hy)
      have ht := total (b xy)
      rw [he, ((T.mem_anti _ _).mp hxy).2.2] at ht
      have hn : (b xy).1 + (b xy).2 = n := by
        have h := shift (p+r) ((b xy).1 + (b xy).2)
        rw [← ht] at h
        exact h.symm
      rw [hn] at ht
      exact ⟨he, Finset.HasAntidiagonal.mem_antidiagonal.mpr hn, ht.symm⟩
    have sign (a : ℕ) (x : G) : T.sgn (a • s) x = 1 ∧ T.sgn x (a • s) = 1 := by
      induction a with
      | zero => rw [zero_nsmul, T.sgn_zero_left, T.sgn_zero_right]; exact ⟨rfl, rfl⟩
      | succ a ih => rw [succ_nsmul, T.sgn_add_left, T.sgn_add_right, ih.1, ih.2,
          hl, hr, one_mul]; exact ⟨rfl, rfl⟩
    by_cases he : p+r + n • s = q
    · have hgood := T.good_left (p+r) (n • s) (he.symm ▸ hg)
      rw [ite_eq_left hgood, show k (p+r) q = ((Ring.choose (κ (p+r)) n : ℤ) : ℂ) from ite_eq_left he,
        map_add, Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum, Finset.mul_sum]
      rw [← Finset.sum_subset (s₁ := (Finset.HasAntidiagonal.antidiagonal n).image e)]
      · rw [Finset.sum_image left.injective.injOn]
        refine Finset.sum_congr rfl fun ij _ => ?_
        dsimp only [e, k]
        rw [shift, shift, ite_eq_left rfl, ite_eq_left rfl, T.sgn_add_left, T.sgn_add_right,
          (sign _ _).1, (sign _ _).2, mul_one, mul_one, Int.cast_mul, mul_assoc]
      · intro xy hxy
        obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hxy
        exact (T.mem_anti _ _).mpr ⟨T.K.add_mem hp (T.K.nsmul_mem hs _),
          T.K.add_mem hr' (T.K.nsmul_mem hs _),
          by rw [total, Finset.HasAntidiagonal.mem_antidiagonal.mp hij, he]⟩
      · intro xy hxy hne
        by_cases hx : k p xy.1 = 0
        · rw [hx, mul_zero, zero_mul]
        by_cases hy : k r xy.2 = 0
        · rw [hy, mul_zero]
        obtain ⟨hb, hm, -⟩ := back xy hxy hx hy
        exact (hne (Finset.mem_image.mpr ⟨_, hm, hb⟩)).elim
    · rw [show k (p+r) q = 0 from ite_eq_right he, mul_zero, ite_self]
      refine Finset.sum_eq_zero fun xy hxy => ?_
      by_cases hx : k p xy.1 = 0
      · rw [hx, mul_zero, zero_mul]
      by_cases hy : k r xy.2 = 0
      · rw [hy, mul_zero]
      exact (he (back xy hxy hx hy).2.2).elim

end HodgeAtoms
