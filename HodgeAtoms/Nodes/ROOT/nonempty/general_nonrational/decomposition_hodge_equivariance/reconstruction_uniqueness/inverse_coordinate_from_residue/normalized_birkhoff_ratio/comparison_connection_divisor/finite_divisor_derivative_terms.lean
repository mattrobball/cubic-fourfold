module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Set.Finite.Basic

public section
namespace HodgeAtoms

/-- A divisor insertion is either at the origin or supported on a bulk insertion. -/
@[blueprint "HodgeAtoms.finite_divisor_derivative_terms"]
theorem finite_divisor_derivative_terms
    {D L K H V : Type} [AddCommMonoid L] [Zero H] [Zero V]
    (exY : D → L) (τY_slice : L → (K →₀ ℕ) → H) (v : L → (K →₀ ℕ) → V)
    (ζ : L → (K →₀ ℕ) → H)
    (hζ : ∀ l u, (l,u) ≠ 0 → τY_slice l u = 0 → ζ l u = 0)
    (l' : L) (m' : K →₀ ℕ)
    (h : {s : D × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τY_slice y.1 y.2 ≠ 0) ∧
      (exY s.1, 0) + s.2.1 + s.2.2.sum = (l', m')}.Finite) :
      {s : D × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l', m') ∧
        v s.2.1.1 s.2.1.2 ≠ 0 ∧
        ζ s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY_slice y.1 y.2 ≠ 0}.Finite := by
    have h0_fin : {s : D × (L × (K →₀ ℕ)) ×
        (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        s.2.2.1 = 0 ∧ (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l', m') ∧
        v s.2.1.1 s.2.1.2 ≠ 0 ∧ ∀ y ∈ s.2.2.2, τY_slice y.1 y.2 ≠ 0}.Finite := by
      refine (h.image
        fun t => (t.1, t.2.1, (0 : L × (K →₀ ℕ)), t.2.2)).subset ?_
      rintro ⟨dd, ψ, φ, Λ₁⟩ ⟨rfl, hsum, hψ, hΛ⟩
      exact ⟨(dd, ψ, Λ₁), ⟨hψ, hΛ, by rw [add_zero] at hsum; exact hsum⟩, rfl⟩
    have hne_fin : {s : D × (L × (K →₀ ℕ)) ×
        (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        τY_slice s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧ (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l', m') ∧
        v s.2.1.1 s.2.1.2 ≠ 0 ∧ ∀ y ∈ s.2.2.2, τY_slice y.1 y.2 ≠ 0}.Finite := by
      refine Set.Finite.of_finite_image
        (f := fun s : D × (L × (K →₀ ℕ)) ×
            (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) => (s.1, s.2.1, s.2.2.1 :: s.2.2.2))
        (h.subset ?_) ?_
      · rintro _ ⟨⟨dd, ψ, φ, Λ₁⟩, ⟨hφτ, hsum, hψ, hΛ⟩, rfl⟩
        refine ⟨hψ, fun y hy => ?_, by
          change (exY dd, 0) + ψ + (φ :: Λ₁).sum = (l', m')
          rw [List.sum_cons, ← add_assoc]; exact hsum⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hφτ
        · exact hΛ y hy'
      · rintro ⟨dd₁, ψ₁, φ₁, Λ₁⟩ _ ⟨dd₂, ψ₂, φ₂, Λ₂⟩ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg (fun x => x.2.1) heq
        have hL := List.cons.inj (congrArg (fun x => x.2.2) heq)
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext hL.1 hL.2))
    refine (h0_fin.union hne_fin).subset ?_
    rintro ⟨dd, ψ, φ, Λ₁⟩ ⟨hsum, hψ, hφ, hΛ⟩
    by_cases h0 : φ = 0
    · exact Or.inl ⟨h0, hsum, hψ, hΛ⟩
    · exact Or.inr ⟨fun hτ0 => hφ (hζ _ _ h0 hτ0), hsum, hψ, hΛ⟩

end HodgeAtoms
