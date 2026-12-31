module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Set.Finite.Basic

public section
namespace HodgeAtoms

/-- Mark the first insertion and raise its monomial by the differentiated variable. -/
@[blueprint "HodgeAtoms.finite_bulk_derivative_terms"]
theorem finite_bulk_derivative_terms
    {D L K H V : Type} [AddCommMonoid L] [Zero H] [Zero V]
    (ex : D → L) (τ : L → (K →₀ ℕ) → H) (v : L → (K →₀ ℕ) → V)
    (a : K) (l : L) (m : K →₀ ℕ)
    (h : {s : D × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
      (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m + Finsupp.single a 1)}.Finite) :
    {s : D × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v s.2.1.1 s.2.1.2 ≠ 0 ∧ τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite := by
  let u : L × (K →₀ ℕ) := (0, Finsupp.single a 1)
  let f : D × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
      D × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
    fun s => (s.1, s.2.1, (s.2.2.1 + u) :: s.2.2.2)
  refine Set.Finite.of_finite_image (f := f) (h.subset ?_) ?_
  · rintro _ ⟨⟨d,x,y,ys⟩, ⟨hs,hv,hy,hys⟩, rfl⟩
    refine ⟨hv, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · change τ (y.1 + 0) (y.2 + Finsupp.single a 1) ≠ 0
        rw [add_zero]
        exact hy
      · exact hys z hz
    · change (ex d, 0) + x + ((y + u) :: ys).sum = _
      change (ex d, 0) + x + y + ys.sum = (l,m) at hs
      rw [List.sum_cons, add_right_comm y u, ← add_assoc, ← add_assoc, hs]
      exact Prod.ext (add_zero _) rfl
  · rintro ⟨d,x,⟨y,n⟩,ys⟩ _ ⟨d',x',⟨y',n'⟩,ys'⟩ _ he
    obtain ⟨hd, htail⟩ := Prod.mk.inj he
    obtain ⟨hx, hlist⟩ := Prod.mk.inj htail
    obtain ⟨hy, hys⟩ := List.cons.inj hlist
    change (y + 0, n + Finsupp.single a 1) = (y' + 0, n' + Finsupp.single a 1) at hy
    rw [add_zero, add_zero] at hy
    obtain ⟨hy, hn⟩ := Prod.mk.inj hy
    exact Prod.ext hd (Prod.ext hx (Prod.ext (Prod.ext hy (add_right_cancel hn)) hys))

end HodgeAtoms
