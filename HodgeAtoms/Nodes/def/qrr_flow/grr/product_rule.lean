module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Order.Interval.Finset.Nat

public section
namespace HodgeAtoms
open Finset

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

private theorem qrrFlowGRRTimeSplit (f : ℕ → ℕ → M) (r : ℕ) :
    ((r+1 : ℕ) : ℚ) • (∑ i ∈ range (r+2), f i (r+1-i)) =
    ∑ i ∈ range (r+1), (((i+1 : ℕ) : ℚ) • f (i+1) (r-i) +
      ((r-i+1 : ℕ) : ℚ) • f i (r-i+1)) := by
  rw [smul_sum]
  trans ∑ i ∈ range (r+2), ((i : ℚ) • f i (r+1-i) + ((r+1-i : ℕ) : ℚ) • f i (r+1-i))
  · refine sum_congr rfl fun i hi => ?_
    have h : i ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← add_smul, ← Nat.cast_add, Nat.add_sub_of_le h]
  rw [sum_add_distrib, sum_range_succ', sum_range_succ (fun i =>
    ((r+1-i : ℕ) : ℚ) • f i (r+1-i)), sum_add_distrib]
  simp only [Nat.cast_zero, zero_smul, add_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show r+1-i = r-i+1 by omega]

omit [Module ℚ M] in
private theorem qrrFlowGRRSpaceSplit (F : ℕ → ℕ → ℕ → M) (s : ℕ) :
    (∑ h ∈ range (s+1), ∑ k ∈ Icc 1 h, F k (h-k) (s-h)) =
    ∑ k ∈ Icc 1 s, ∑ h ∈ range (s-k+1), F k h (s-k-h) := by
  trans ∑ h ∈ range (s+1), ∑ k ∈ Icc 1 s, if k ≤ h then F k (h-k) (s-h) else 0
  · refine sum_congr rfl fun h hh => ?_
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [mem_filter, mem_Icc]
    simp only [mem_range] at hh
    omega
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_filter]
  simp only [mem_Icc] at hk
  symm
  refine sum_bij (fun h _ => h+k) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_range] at *
    omega
  · intros; omega
  · intro h hh
    simp only [mem_filter, mem_range] at *
    exact ⟨h-k, by omega, by omega⟩
  · intro h _
    rw [Nat.add_sub_cancel, show s-(h+k) = s-k-h by omega]

/-- The Cauchy product of two series in time and codimension satisfies
the sum of the insertion rules of the two factors. -/
theorem qrrFlowGRRProductRule (F : ℕ → ℕ → ℕ → ℕ → M)
    (A B : ℕ → ℕ → ℕ → ℕ → ℕ → M)
    (ha : ∀ i h j t, ((i+1 : ℕ) : ℚ) • F (i+1) h j t =
      ∑ k ∈ Icc 1 h, A k i (h-k) j t)
    (hb : ∀ i h j t, ((j+1 : ℕ) : ℚ) • F i h (j+1) t =
      ∑ k ∈ Icc 1 t, B k i h j (t-k)) (r s : ℕ) :
    ((r+1 : ℕ) : ℚ) • (∑ i ∈ range (r+2), ∑ h ∈ range (s+1), F i h (r+1-i) (s-h)) =
    ∑ k ∈ Icc 1 s, ∑ i ∈ range (r+1), ∑ h ∈ range (s-k+1),
      (A k i h (r-i) (s-k-h) + B k i h (r-i) (s-k-h)) := by
  rw [qrrFlowGRRTimeSplit (fun i j => ∑ h ∈ range (s+1), F i h j (s-h)), sum_comm (s := Icc 1 s)]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_sum, ha, hb, sum_add_distrib]
  congr 1
  · exact qrrFlowGRRSpaceSplit (fun k h t => A k i h (r-i) t) s
  · trans ∑ h ∈ range (s+1), ∑ k ∈ Icc 1 h, B k i (s-h) (r-i) (h-k)
    · rw [← sum_range_reflect (fun h => ∑ k ∈ Icc 1 h, B k i (s-h) (r-i) (h-k))]
      refine sum_congr rfl fun h hh => ?_
      simp only [mem_range] at hh
      rw [Nat.add_sub_cancel, show s-(s-h) = h by omega]
    rw [qrrFlowGRRSpaceSplit (fun k h t => B k i t (r-i) h)]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_range_reflect (fun h => B k i h (r-i) (s-k-h))]
    refine sum_congr rfl fun h hh => ?_
    simp only [mem_range] at hh
    rw [Nat.add_sub_cancel, show s-k-(s-k-h) = h by omega]

/-- Three insertions, on the node and the two branches, differentiate
the signed convolution in that order. -/
theorem qrrFlowGRRTripleRule (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M)
    (A B C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M)
    (ha : ∀ u v i h j t, ((u+1 : ℕ) : ℚ) • F (u+1) v i h j t =
      ∑ k ∈ Icc 1 v, A k u (v-k) i h j t)
    (hb : ∀ u v i h j t, ((i+1 : ℕ) : ℚ) • F u v (i+1) h j t =
      ∑ k ∈ Icc 1 h, B k u v i (h-k) j t)
    (hc : ∀ u v i h j t, ((j+1 : ℕ) : ℚ) • F u v i h (j+1) t =
      ∑ k ∈ Icc 1 t, C k u v i h j (t-k)) (r s : ℕ) :
    ((r+1 : ℕ) : ℚ) • (∑ u ∈ range (r+2), ∑ v ∈ range (s+1),
      ∑ i ∈ range (r+1-u+1), ∑ h ∈ range (s-v+1), F u v i h (r+1-u-i) (s-v-h)) =
    ∑ k ∈ Icc 1 s, ∑ u ∈ range (r+1), ∑ v ∈ range (s-k+1),
      ∑ i ∈ range (r-u+1), ∑ h ∈ range (s-k-v+1),
        (A k u v i h (r-u-i) (s-k-v-h) +
          (B k u v i h (r-u-i) (s-k-v-h) + C k u v i h (r-u-i) (s-k-v-h))) := by
  let G := fun u v j t => ∑ i ∈ range (j+1), ∑ h ∈ range (t+1), F u v i h (j-i) (t-h)
  let P := fun k u v j t => ∑ i ∈ range (j+1), ∑ h ∈ range (t+1), A k u v i h (j-i) (t-h)
  let Q := fun k u v j t => ∑ i ∈ range (j+1), ∑ h ∈ range (t+1),
    (B k u v i h (j-i) (t-h) + C k u v i h (j-i) (t-h))
  have hp : ∀ u v j t, ((u+1 : ℕ) : ℚ) • G (u+1) v j t =
      ∑ k ∈ Icc 1 v, P k u (v-k) j t := by
    intro u v j t
    simp only [G, P, smul_sum, ha]
    rw [sum_comm (s := Icc 1 v)]
    exact sum_congr rfl fun _ _ => sum_comm
  have hq := fun u v => qrrFlowGRRProductRule (F u v) (fun k => B k u v)
    (fun k => C k u v) (hb u v) (hc u v)
  simpa only [G, P, Q, sum_add_distrib] using qrrFlowGRRProductRule G P Q hp hq r s

/-- Initial values and the three insertion identities determine the
twisted series on the glued space. -/
theorem qrrFlowGRRFlowUnique (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M)
    (A B C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M)
    (ha : ∀ u v i h j t, ((u+1 : ℕ) : ℚ) • F (u+1) v i h j t =
      ∑ k ∈ Icc 1 v, A k u (v-k) i h j t)
    (hb : ∀ u v i h j t, ((i+1 : ℕ) : ℚ) • F u v (i+1) h j t =
      ∑ k ∈ Icc 1 h, B k u v i (h-k) j t)
    (hc : ∀ u v i h j t, ((j+1 : ℕ) : ℚ) • F u v i h (j+1) t =
      ∑ k ∈ Icc 1 t, C k u v i h j (t-k))
    (T : ℕ → M →ₗ[ℚ] M) (Z : ℕ → ℕ → M)
    (hz : ∀ r s, ((r+1 : ℕ) : ℚ) • Z (r+1) s = ∑ k ∈ Icc 1 s, T k (Z r (s-k)))
    (h0 : ∀ s, Z 0 s = ∑ v ∈ range (s+1), ∑ h ∈ range (s-v+1), F 0 v 0 h 0 (s-v-h))
    (ht : ∀ k, 0 < k → ∀ u v i h j t, T k (F u v i h j t) =
      A k u v i h j t + (B k u v i h j t + C k u v i h j t))
    (r s : ℕ) :
    Z r s = ∑ u ∈ range (r+1), ∑ v ∈ range (s+1),
      ∑ i ∈ range (r-u+1), ∑ h ∈ range (s-v+1), F u v i h (r-u-i) (s-v-h) := by
  induction r generalizing s with
  | zero => simpa only [Nat.zero_sub, Nat.zero_add, sum_range_one] using h0 s
  | succ r ih =>
    have hn : ((r+1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have inj : Function.Injective (fun x : M => ((r+1 : ℕ) : ℚ) • x) :=
      Function.LeftInverse.injective (g := fun x => ((r+1 : ℕ) : ℚ)⁻¹ • x) (inv_smul_smul₀ hn)
    apply inj
    dsimp only
    rw [hz, qrrFlowGRRTripleRule F A B C ha hb hc r s]
    refine sum_congr rfl fun k hk => ?_
    rw [ih]
    simp only [map_sum, ht k (mem_Icc.mp hk).1]

end HodgeAtoms
