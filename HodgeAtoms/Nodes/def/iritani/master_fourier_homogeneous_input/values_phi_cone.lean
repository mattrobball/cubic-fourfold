module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Decomposition of an element of a two-ray cone over a submonoid. -/
@[blueprint "master_fourier_homogeneous_input_values_phi_cone_decomp"]
theorem cone_decomp {Λ : Type*} [AddCommGroup Λ] (QW : AddSubmonoid Λ) (g₁ g₂ : Λ)
    {l : Λ} (hl : l ∈ QW ⊔ AddSubmonoid.closure {g₁} ⊔ AddSubmonoid.closure {g₂}) :
    ∃ (q : Λ) (a b : ℕ), q ∈ QW ∧ l = q + a • g₁ + b • g₂ := by
  have hmem : ∀ (g : Λ) (y : Λ), y ∈ AddSubmonoid.closure {g} → ∃ n : ℕ, y = n • g := by
    intro g y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem z hz =>
      simp only [Set.mem_singleton_iff] at hz
      exact ⟨1, by rw [hz, one_nsmul]⟩
    | zero => exact ⟨0, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      obtain ⟨n₁, rfl⟩ := ih₁
      obtain ⟨n₂, rfl⟩ := ih₂
      exact ⟨n₁ + n₂, by rw [add_nsmul]⟩
  rw [AddSubmonoid.mem_sup] at hl
  obtain ⟨u, hu, v, hv, huv⟩ := hl
  rw [AddSubmonoid.mem_sup] at hu
  obtain ⟨q, hq, s, hs, hqs⟩ := hu
  obtain ⟨a, rfl⟩ := hmem g₁ s hs
  obtain ⟨b, rfl⟩ := hmem g₂ v hv
  refine ⟨q, a, b, hq, ?_⟩
  rw [← huv, ← hqs, add_assoc]

/-- A weight agreeing with a positive energy `e₀` on the base submonoid and positive on the
two rays is positive on nonzero cone elements. -/
@[blueprint "master_fourier_homogeneous_input_values_phi_cone_pos"]
theorem cone_pos {Λ : Type*} [AddCommGroup Λ] (QW : AddSubmonoid Λ)
    (e₀ : Λ →+ ℤ) (φ : Λ →+ ℝ) (g₁ g₂ : Λ)
    (hφQW : ∀ q ∈ QW, φ q = (e₀ q : ℝ))
    (hpos : ∀ q ∈ QW, q ≠ 0 → 0 < e₀ q)
    (hg₁ : 0 < φ g₁) (hg₂ : 0 < φ g₂)
    {l : Λ} (hl : l ∈ QW ⊔ AddSubmonoid.closure {g₁} ⊔ AddSubmonoid.closure {g₂})
    (hl0 : l ≠ 0) : 0 < φ l := by
  obtain ⟨q, a, b, hq, rfl⟩ := cone_decomp QW g₁ g₂ hl
  rw [map_add, map_add, map_nsmul, map_nsmul]
  simp only [nsmul_eq_mul]
  have hq0 : (0 : ℝ) ≤ φ q := by
    rw [hφQW q hq]
    by_cases hq0' : q = 0
    · rw [hq0', map_zero]
      simp
    · exact_mod_cast le_of_lt (hpos q hq hq0')
  have ha0 : (0 : ℝ) ≤ (a : ℝ) * φ g₁ := by
    have h1 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.zero_le a
    positivity
  have hb0 : (0 : ℝ) ≤ (b : ℝ) * φ g₂ := by
    have h1 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.zero_le b
    positivity
  by_contra hcon
  push Not at hcon
  have hq00 : φ q = 0 := le_antisymm (by linarith) hq0
  have ha00 : (a : ℝ) * φ g₁ = 0 := le_antisymm (by linarith) ha0
  have hb00 : (b : ℝ) * φ g₂ = 0 := le_antisymm (by linarith) hb0
  have hq0' : q = 0 := by
    by_contra hqne
    have h1 : (0 : ℝ) < φ q := by
      rw [hφQW q hq]
      exact_mod_cast hpos q hq hqne
    linarith
  have ha0' : a = 0 := by
    by_contra hane
    have h1 : (0 : ℝ) < (a : ℝ) * φ g₁ :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hane) hg₁
    linarith
  have hb0' : b = 0 := by
    by_contra hbne
    have h1 : (0 : ℝ) < (b : ℝ) * φ g₂ :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hbne) hg₂
    linarith
  apply hl0
  rw [hq0', ha0', hb0']
  simp

/-- Finite sublevel sets in a two-ray cone for a weight agreeing with `e₀` on the base. -/
@[blueprint "master_fourier_homogeneous_input_values_phi_cone_finite"]
theorem cone_finite {Λ : Type*} [AddCommGroup Λ] (QW : AddSubmonoid Λ)
    (e₀ : Λ →+ ℤ) (φ : Λ →+ ℝ) (g₁ g₂ : Λ)
    (hφQW : ∀ q ∈ QW, φ q = (e₀ q : ℝ))
    (hnn : ∀ q ∈ QW, 0 ≤ e₀ q)
    (hfinQW : ∀ B : ℝ, {q ∈ QW | (e₀ q : ℝ) ≤ B}.Finite)
    (hg₁ : 0 < φ g₁) (hg₂ : 0 < φ g₂) (B : ℝ) :
    {l ∈ QW ⊔ AddSubmonoid.closure {g₁} ⊔ AddSubmonoid.closure {g₂} | φ l ≤ B}.Finite := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (B / φ g₁)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (B / φ g₂)
  have hB1 : B < n₁ * φ g₁ := (div_lt_iff₀ hg₁).mp hn₁
  have hB2 : B < n₂ * φ g₂ := (div_lt_iff₀ hg₂).mp hn₂
  have himg : {t : Λ × ℕ × ℕ | t.1 ∈ QW ∧ (e₀ t.1 : ℝ) ≤ B ∧ t.2.1 ∈ Finset.range n₁ ∧ t.2.2 ∈ Finset.range n₂}.Finite := by
    refine Set.Finite.subset (Set.Finite.prod (hfinQW B) (Set.Finite.prod (Finset.range n₁).finite_toSet (Finset.range n₂).finite_toSet)) ?_
    rintro ⟨q, a, b⟩ hx
    exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, hx.2.2.2⟩
  refine Set.Finite.subset (himg.image (fun t => t.1 + t.2.1 • g₁ + t.2.2 • g₂)) ?_
  rintro l ⟨hl, hlB⟩
  obtain ⟨q, a, b, hq, rfl⟩ := cone_decomp QW g₁ g₂ hl
  have hφl : φ (q + a • g₁ + b • g₂) =
      φ q + (a : ℝ) * φ g₁ + (b : ℝ) * φ g₂ := by
    rw [map_add, map_add, map_nsmul, map_nsmul]
    simp [nsmul_eq_mul]
  have hqnn : (0 : ℝ) ≤ φ q := by
    rw [hφQW q hq]
    exact_mod_cast hnn q hq
  have ha0 : (0 : ℝ) ≤ (a : ℝ) * φ g₁ := by
    have h1 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.zero_le a
    positivity
  have hb0 : (0 : ℝ) ≤ (b : ℝ) * φ g₂ := by
    have h1 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.zero_le b
    positivity
  have hqB : (e₀ q : ℝ) ≤ B := by
    rw [hφl] at hlB
    rw [← hφQW q hq]
    linarith
  have haB : a < n₁ := by
    rw [hφl] at hlB
    have hle : (a : ℝ) * φ g₁ ≤ B := by linarith
    have hlt : (a : ℝ) < n₁ := by
      by_contra hcon
      push Not at hcon
      have hle2 : (n₁ : ℝ) * φ g₁ ≤ (a : ℝ) * φ g₁ :=
        mul_le_mul_of_nonneg_right hcon hg₁.le
      linarith [hle, hB1, hle2]
    exact_mod_cast hlt
  have hbB : b < n₂ := by
    rw [hφl] at hlB
    have hle : (b : ℝ) * φ g₂ ≤ B := by linarith
    have hlt : (b : ℝ) < n₂ := by
      by_contra hcon
      push Not at hcon
      have hle2 : (n₂ : ℝ) * φ g₂ ≤ (b : ℝ) * φ g₂ :=
        mul_le_mul_of_nonneg_right hcon hg₂.le
      linarith [hle, hB2, hle2]
    exact_mod_cast hlt
  exact ⟨⟨q, a, b⟩, ⟨hq, hqB, Finset.mem_range.mpr haB, Finset.mem_range.mpr hbB⟩, rfl⟩

end HodgeAtoms
