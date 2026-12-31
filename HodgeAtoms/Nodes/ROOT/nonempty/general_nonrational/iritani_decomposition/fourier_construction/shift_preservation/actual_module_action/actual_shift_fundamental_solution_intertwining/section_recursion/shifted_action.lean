module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- A biadditive form vanishes on two subgroups when an injective multiple of it is the
difference of the two forms obtained by applying a nilpotent operator to the first and to the
second variable. -/
@[blueprint "HodgeAtoms.bilinear_eq_zero_of_nilpotent_difference"]
theorem bilinear_eq_zero_of_nilpotent_difference {M N P : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (B : M →+ N →+ P) (h : M →+ M) (h' : N →+ N) (K : AddSubgroup M) (K' : AddSubgroup N)
    (hK : ∀ x ∈ K, h x ∈ K) (hK' : ∀ y ∈ K', h' y ∈ K') (m n : ℕ)
    (hm : ∀ x ∈ K, h^[m] x = 0) (hn : ∀ y ∈ K', h'^[n] y = 0)
    (u : P → P) (hu : ∀ p, u p = 0 → p = 0)
    (hB : ∀ x ∈ K, ∀ y ∈ K', u (B x y) = B (h x) y - B x (h' y)) :
    ∀ x ∈ K, ∀ y ∈ K', B x y = 0 := by
  have mem : ∀ (a : ℕ), ∀ x ∈ K, h^[a] x ∈ K := by
    intro a
    induction a with
    | zero => exact fun x hx => hx
    | succ a ih => exact fun x hx => ih (h x) (hK x hx)
  have mem' : ∀ (b : ℕ), ∀ y ∈ K', h'^[b] y ∈ K' := by
    intro b
    induction b with
    | zero => exact fun y hy => hy
    | succ b ih => exact fun y hy => ih (h' y) (hK' y hy)
  have zero : ∀ a, m ≤ a → ∀ x ∈ K, h^[a] x = 0 := by
    intro a ha x hx
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Function.iterate_add_apply]
    exact hm _ (mem c x hx)
  have zero' : ∀ b, n ≤ b → ∀ y ∈ K', h'^[b] y = 0 := by
    intro b hb y hy
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [Function.iterate_add_apply]
    exact hn _ (mem' c y hy)
  have key : ∀ t a b : ℕ, m + n ≤ a + b + t → ∀ x ∈ K, ∀ y ∈ K', B (h^[a] x) (h'^[b] y) = 0 := by
    intro t
    induction t with
    | zero =>
      intro a b hab x hx y hy
      rcases le_or_gt m a with ha | ha
      · rw [zero a ha x hx, map_zero, AddMonoidHom.zero_apply]
      · rw [zero' b (by omega) y hy, map_zero]
    | succ t ih =>
      intro a b hab x hx y hy
      have h1 := ih (a + 1) b (by omega) x hx y hy
      have h2 := ih a (b + 1) (by omega) x hx y hy
      rw [Function.iterate_succ_apply'] at h1 h2
      refine hu _ ?_
      rw [hB _ (mem a x hx) _ (mem' b y hy), h1, h2, sub_zero]
  exact fun x hx y hy => key (m + n) 0 0 (by omega) x hx y hy

end HodgeAtoms
