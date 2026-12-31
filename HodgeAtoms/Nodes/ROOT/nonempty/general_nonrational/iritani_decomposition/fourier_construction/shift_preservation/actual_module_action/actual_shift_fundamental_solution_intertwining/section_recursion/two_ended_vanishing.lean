module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.shifted_action
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- A family of biadditive forms on two localizable modules vanishes when it is bounded below in
energy, satisfies the two-ended divisor relations modulo smaller classes, is separated by the
weights of these relations, and vanishes at the exceptional classes. -/
@[blueprint "HodgeAtoms.two_ended_forms_eq_zero"]
theorem two_ended_forms_eq_zero {A R H C D Ξ J : Type*} [CommRing A] [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup C] [Zero D] [Fintype J]
    (E : C → H →+ H →+ A) (κ : D → C) (m : C →+ ℤ) (c : ℤ)
    (positive : ∀ e, e ≠ 0 → 0 < m (κ e))
    (bounded : ∀ d a b, E d a b ≠ 0 → c ≤ m d)
    (φ φ' : R →+* A)
    (left : ∀ d p a b, E d (p • a) b = φ p * E d a b)
    (right : ∀ d p a b, E d a (p • b) = φ' p * E d a b)
    (h : Ξ → H →+ H) (hsmul : ∀ ξ (p : R) a, h ξ (p • a) = p • h ξ a) (s : Ξ → C → A)
    (relation : ∀ d, (∀ e, e ≠ 0 → E (d - κ e) = 0) →
      ∀ ξ a b, s ξ d * E d a b = E d (h ξ a) b - E d a (h ξ b))
    (K : J → AddSubgroup H) (Ksmul : ∀ j (p : R), ∀ a ∈ K j, p • a ∈ K j)
    (Kh : ∀ j ξ, ∀ a ∈ K j, h ξ a ∈ K j)
    (split : ∀ a, ∃ (p : R) (x : J → H), IsUnit (φ p) ∧ IsUnit (φ' p) ∧ (∀ j, x j ∈ K j) ∧
      p • a = ∑ j, x j)
    (w : Ξ → J → R) (n : ℕ)
    (nilpotent : ∀ ξ j, ∀ a ∈ K j, (fun x => h ξ x - w ξ j • x)^[n] a = 0)
    (δ : J → C)
    (separate : ∀ i j d, (i = j ∧ d = δ j) ∨
      ∃ ξ, IsUnit (s ξ d - φ (w ξ i) + φ' (w ξ j)))
    (exceptional : ∀ j, ∀ a ∈ K j, ∀ b ∈ K j, E (δ j) a b = 0) :
    ∀ d, E d = 0 := by
  have main : ∀ t : ℕ, ∀ d, m d < c + t → E d = 0 := by
    intro t
    induction t with
    | zero =>
      intro d hd
      ext a b
      by_contra hne
      have := bounded d a b hne
      simp only [Nat.cast_zero] at hd
      omega
    | succ t ih =>
      intro d hd
      have lower : ∀ e, e ≠ 0 → E (d - κ e) = 0 := by
        intro e he
        apply ih
        rw [map_sub]
        have := positive e he
        push_cast at hd
        omega
      have rel := relation d lower
      have blocks : ∀ i j, ∀ a ∈ K i, ∀ b ∈ K j, E d a b = 0 := by
        intro i j
        rcases separate i j d with ⟨rfl, rfl⟩ | ⟨ξ, hu⟩
        · exact exceptional i
        · let f (i : J) : H →+ H :=
            { toFun := fun x => h ξ x - w ξ i • x
              map_zero' := by simp
              map_add' := fun x y => by rw [map_add, smul_add]; abel }
          refine bilinear_eq_zero_of_nilpotent_difference (E d) (f i) (f j) (K i) (K j)
            (fun x hx => sub_mem (Kh i ξ x hx) (Ksmul i _ x hx))
            (fun x hx => sub_mem (Kh j ξ x hx) (Ksmul j _ x hx)) n n
            (nilpotent ξ i) (nilpotent ξ j)
            (fun p => (s ξ d - φ (w ξ i) + φ' (w ξ j)) * p) (fun p hp => ?_) ?_
          · exact (hu.mul_right_eq_zero).mp hp
          · intro x _ y _
            have hr := rel ξ x y
            change _ = E d (h ξ x - w ξ i • x) y - E d x (h ξ y - w ξ j • y)
            rw [map_sub, map_sub, AddMonoidHom.sub_apply, left, right]
            linear_combination hr
      ext a b
      obtain ⟨p, x, hp, _, hx, ha⟩ := split a
      obtain ⟨q, y, _, hq, hy, hb⟩ := split b
      have hz : φ p * (φ' q * E d a b) = 0 := by
        rw [← right, ← left, ha, hb, map_sum (E d), AddMonoidHom.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => blocks i j _ (hx i) _ (hy j)
      exact (hq.mul_right_eq_zero).mp ((hp.mul_right_eq_zero).mp hz)
  intro d
  refine main (m d - c + 1).toNat d ?_
  have := Int.self_le_toNat (m d - c + 1)
  omega

end HodgeAtoms
