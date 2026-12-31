module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace HodgeAtoms

/-- A sum over the decompositions of an element of a cancellative monoid in which exactly one part
lies in the image of an injective map is the sum over the source of that map. -/
@[blueprint "HodgeAtoms.sum_antidiagonal_split"]
theorem sum_antidiagonal_split {M D R : Type*} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    [AddCommMonoid R] [DecidableEq D] (f : D → M) (hf : Function.Injective f)
    (hc : ∀ x y z : M, x + y = x + z → y = z) (ε : M) (s : Finset D) (Φ : M × M → R)
    (Φ₁ Φ₂ : D → R) (h₁ : ∀ e x, f e + x = ε → Φ (f e, x) = Φ₁ e)
    (h₂ : ∀ e x, x + f e = ε → Φ (x, f e) = Φ₂ e)
    (hor : ∀ x y, x + y = ε → (∃ e, f e = x) ∨ ∃ e, f e = y)
    (hne : ∀ e e', f e + f e' ≠ ε)
    (h₁' : ∀ e, (e ∉ s ∨ ∀ x, f e + x ≠ ε) → Φ₁ e = 0)
    (h₂' : ∀ e, (e ∉ s ∨ ∀ x, f e + x ≠ ε) → Φ₂ e = 0) :
    ∑ p ∈ Finset.antidiagonal ε, Φ p = ∑ e ∈ s, (Φ₁ e + Φ₂ e) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal ε) (fun p => ∃ e, f e = p.1),
    Finset.sum_add_distrib]
  congr 1
  · symm
    refine Finset.sum_bij_ne_zero (fun e _ h => (f e, Classical.choose
      (show ∃ x, f e + x = ε by by_contra hn; exact h (h₁' e (Or.inr (not_exists.mp hn)))))) ?_ ?_ ?_ ?_
    · intro e _ h
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨Classical.choose_spec (show ∃ x, f e + x = ε by
        by_contra hn; exact h (h₁' e (Or.inr (not_exists.mp hn)))), e, rfl⟩
    · intro e _ _ e' _ _ h
      exact hf (congrArg Prod.fst h)
    · rintro ⟨p, q⟩ hp hq
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      obtain ⟨hpq, e, he⟩ := hp
      simp only at he hpq
      subst he
      have hv := h₁ e q hpq
      have hn : Φ₁ e ≠ 0 := fun h => hq (hv.trans h)
      refine ⟨e, by_contra fun h => hn (h₁' e (Or.inl h)), hn, Prod.ext rfl (hc (f e) _ _ ?_)⟩
      exact (Classical.choose_spec (⟨q, hpq⟩ : ∃ x, f e + x = ε)).trans hpq.symm
    · intro e _ h
      exact (h₁ e _ (Classical.choose_spec (show ∃ x, f e + x = ε by
        by_contra hn; exact h (h₁' e (Or.inr (not_exists.mp hn)))))).symm
  · symm
    have ex : ∀ e, Φ₂ e ≠ 0 → ∃ x, x + f e = ε := by
      intro e h
      by_contra hn
      exact h (h₂' e (Or.inr fun x hx => hn ⟨x, (add_comm _ _).trans hx⟩))
    refine Finset.sum_bij_ne_zero (fun e _ h => (Classical.choose (ex e h), f e)) ?_ ?_ ?_ ?_
    · intro e _ h
      have hs := Classical.choose_spec (ex e h)
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨hs, ?_⟩
      rintro ⟨e', he'⟩
      exact hne e' e ((congrArg (· + f e) he').trans hs)
    · intro e _ _ e' _ _ h
      exact hf (congrArg Prod.snd h)
    · rintro ⟨p, q⟩ hp hq
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      obtain ⟨hpq, hno⟩ := hp
      obtain ⟨e, he⟩ := (hor p q hpq).resolve_left hno
      subst he
      have hv := h₂ e p hpq
      have hn : Φ₂ e ≠ 0 := fun h => hq (hv.trans h)
      refine ⟨e, by_contra fun h => hn (h₂' e (Or.inl h)), hn, Prod.ext (hc (f e) _ _ ?_) rfl⟩
      exact (add_comm _ _).trans ((Classical.choose_spec (ex e hn)).trans (hpq.symm.trans (add_comm _ _)))
    · intro e _ h
      exact (h₂ e _ (Classical.choose_spec (ex e h))).symm

end HodgeAtoms
