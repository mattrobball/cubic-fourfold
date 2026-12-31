module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units

public section

namespace HodgeAtoms

/-- Reduce a cleared expression to its numerator and single poles. Only the
factors and the numerator need to commute, even in a noncommutative algebra. -/
theorem mem_of_commuting_poles_cleared {K R I : Type*} [Field K] [Ring R] [Algebra K R]
    (P : R → Prop) (z q : R) (d : I → R)
    (hsub : ∀ x y, P x → P y → P (x - y))
    (hsmul : ∀ (c : K) x, P x → P (c • x))
    (hz : ∀ x, P (z * x) → P x)
    (hu : ∀ i, IsUnit (d i)) (hc : ∀ i j, Commute (d i) (d j))
    (hd : ∀ i j, i ≠ j → ∃ c : K, c ≠ 0 ∧ d i - d j = c • z)
    (hq : P q) (hcomm : ∀ i, Commute (d i) q)
    (hp : ∀ i, P (q * Ring.inverse (d i)))
    (l : List I) (hl : l.Nodup) (e : ℕ) (x : R)
    (he : (l.map d).prod * (z ^ e * x) = q) : P x := by
  have hprod (a : I) (t : List I) : Commute (d a) (t.map d).prod := by
    apply Commute.list_prod_right
    intro r hr
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
    exact hc a b
  have step (t : List I) (ht : t.Nodup) (a : I) (ha : a ∉ t) (v : R)
      (hv : d a * ((t.map d).prod * v) = q) : P v := by
    induction t generalizing a v with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul] at hv
      have eq : v = q * Ring.inverse (d a) := by
        apply (hu a).mul_left_cancel
        rw [hv, (hcomm a).left_comm, Ring.mul_inverse_cancel _ (hu a), mul_one]
      rw [eq]
      exact hp a
    | cons b t ih =>
      obtain ⟨hb, ht'⟩ := List.nodup_cons.mp ht
      have hab : a ≠ b := fun h => ha (List.mem_cons.mpr (.inl h))
      have hat : a ∉ t := fun h => ha (List.mem_cons.mpr (.inr h))
      rw [List.map_cons, List.prod_cons, mul_assoc (d b)] at hv
      have h₁ : P (d a * v) := by
        apply ih ht' b hb
        rw [← (hprod a t).left_comm, ← (hc a b).left_comm, hv]
      have h₂ : P (d b * v) := by
        apply ih ht' a hat
        rw [← (hprod b t).left_comm, hv]
      obtain ⟨c, hn, eq⟩ := hd a b hab
      have h := hsmul c⁻¹ _ (hsub _ _ h₁ h₂)
      rw [← sub_mul, eq, smul_mul_assoc, inv_smul_smul₀ hn] at h
      exact hz v h
  have hzx : P (z ^ e * x) := by
    cases l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul] at he
      exact he.symm ▸ hq
    | cons a t =>
      rw [List.map_cons, List.prod_cons, mul_assoc] at he
      exact step t (List.nodup_cons.mp hl).2 a (List.nodup_cons.mp hl).1 _ he
  clear he
  induction e with
  | zero => simpa using hzx
  | succ e ih =>
    rw [pow_succ', mul_assoc] at hzx
    exact ih (hz _ hzx)

end HodgeAtoms
