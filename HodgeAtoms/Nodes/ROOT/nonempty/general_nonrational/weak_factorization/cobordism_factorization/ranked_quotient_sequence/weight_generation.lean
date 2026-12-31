module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Order.SupIndep
public import Mathlib.Algebra.Ring.Basic

public section

open Pointwise

namespace HodgeAtoms

/-- Two multiplicative families of weight subgroups, the first one independent, agree in every
degree as soon as they share enough vectors in degrees zero and one and degree one generates. -/
@[blueprint "HodgeAtoms.weight_le_of_generated_degree_one"]
theorem weight_le_of_generated_degree_one {R : Type*} [Ring R] (A : ℕ → AddSubgroup R)
    (N H : ℕ → ℤ → AddSubgroup R)
    (hNmul : ∀ {m n : ℕ} {v w : ℤ} {a b : R}, a ∈ N m v → b ∈ N n w → a * b ∈ N (m + n) (v + w))
    (hHmul : ∀ {m n : ℕ} {v w : ℤ} {a b : R}, a ∈ H m v → b ∈ H n w → a * b ∈ H (m + n) (v + w))
    (h0 : A 0 ≤ ⨆ w, N 0 w ⊓ H 0 w) (h1 : A 1 ≤ ⨆ w, N 1 w ⊓ H 1 w)
    (hgen : ∀ d, A (d + 1) ≤ AddSubgroup.closure ((A d : Set R) * (A 1 : Set R)))
    (hind : ∀ d, iSupIndep (N d)) (hN : ∀ d w, N d w ≤ A d) (d : ℕ) (w : ℤ) :
    N d w ≤ H d w := by
  have hA : ∀ d, A d ≤ ⨆ w, N d w ⊓ H d w := by
    intro d
    induction d with
    | zero => exact h0
    | succ d ih =>
      refine (hgen d).trans ((AddSubgroup.closure_le _).2 ?_)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a * b ∈ ⨆ w, N (d + 1) w ⊓ H (d + 1) w
      have ha' := ih ha
      have hb' := h1 hb
      clear ha hb
      induction ha' using AddSubgroup.iSup_induction' with
      | hp v a ha =>
        induction hb' using AddSubgroup.iSup_induction' with
        | hp u b hb =>
          exact AddSubgroup.mem_iSup_of_mem (v + u) ⟨hNmul ha.1 hb.1, hHmul ha.2 hb.2⟩
        | h1 => simp
        | hadd x y _ _ hx hy => simpa only [mul_add] using add_mem hx hy
      | h1 => simp
      | hadd x y _ _ hx hy => simpa only [add_mul] using add_mem hx hy
  intro x hx
  have hx' : x ∈ (N d w ⊓ H d w) ⊔ ⨆ (u : ℤ) (_ : u ≠ w), N d u ⊓ H d u := by
    rw [← iSup_split_single (fun u => N d u ⊓ H d u) w]
    exact hA d (hN d w hx)
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx'
  have hzN : z ∈ N d w := by
    have := sub_mem hx hy.1
    rwa [add_sub_cancel_left] at this
  have hle : (⨆ (u : ℤ) (_ : u ≠ w), N d u ⊓ H d u) ≤ ⨆ (u : ℤ) (_ : u ≠ w), N d u :=
    iSup₂_mono fun _ _ => inf_le_left
  have hz' : z ∈ ⨆ (u : ℤ) (_ : u ≠ w), N d u := hle hz
  have hz0 : z = 0 := AddSubgroup.disjoint_def.1 (hind d w) hzN hz'
  simpa [hz0] using hy.2

end HodgeAtoms
