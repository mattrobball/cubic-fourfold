module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_extension

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- The cone and rank bounds used in the heat step: folding the heat variable preserves the
exponent cone, shifting down by `e₀ = (0, 1)` in the exponent of the equivariant parameter
preserves the cone, the `s` rank is less than twice the `ε` rank, and on the slice `m s = 0`
the `ε` exponent is bounded by the power of the equivariant parameter. -/
@[blueprint "HodgeAtoms.heatCone_flow_bounds"]
theorem heatCone_flow_bounds {N J : Type*} [AddCommGroup N] [LinearOrder J]
    (D : AddSubmonoid N) (am : N →+ ℤ) (s ε : J) (hsε : s ≠ ε) :
    let A := heatCone D s ε
    let e₀ : N × ℤ := (0, 1)
    (∀ g, heatFold s ε g ∈ A ↔ g ∈ A) ∧
    (∀ l m, (l - e₀, m + Finsupp.single s 1) ∈ A → (l, m) ∈ A) ∧
    (∀ l m, (l - (e₀ + e₀), m + Finsupp.single ε 1) ∈ A → (l, m) ∈ A) ∧
    2 * heatRank am ε (0, Finsupp.single s 1) < heatRank am ε (0, Finsupp.single ε 1) ∧
    (∀ l m, (l, m) ∈ A → m s = 0 →
      0 ≤ l.2 + (m ε : ℤ) ∧ m ε ≤ (3 * (l.2 + (m ε : ℤ))).toNat) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [mem_heatCone, mem_heatCone, heatFold_def]
    constructor
    · rintro ⟨hD, hle⟩
      refine ⟨hD, ?_⟩
      simp [hsε, Ne.symm hsε] at hle ⊢
      omega
    · rintro ⟨hD, hle⟩
      refine ⟨hD, ?_⟩
      simp [hsε, Ne.symm hsε] at hle ⊢
      omega
  · intro l m h
    rw [mem_heatCone] at h ⊢
    have h1 : l.1 ∈ D := by simpa using h.1
    refine ⟨h1, ?_⟩
    have hle := h.2
    simp [Ne.symm hsε] at hle ⊢
    omega
  · intro l m h
    rw [mem_heatCone] at h ⊢
    have h1 : l.1 ∈ D := by simpa using h.1
    refine ⟨h1, ?_⟩
    have hle := h.2
    simp [hsε] at hle ⊢
    omega
  · have hL : heatRank am ε (0, Finsupp.single s 1) = 1 := by
      rw [heatRank_apply]
      simp [Ne.symm hsε]
    have hR : heatRank am ε (0, Finsupp.single ε 1) = 3 := by
      rw [heatRank_apply]
      simp
    rw [hL, hR]
    norm_num
  · intro l m h ms
    rw [mem_heatCone] at h
    have hle : (0 : ℤ) ≤ 3 * l.2 + 2 * (m ε : ℤ) := by
      simpa only [ms, Nat.cast_zero, add_zero] using h.2
    have he : (0 : ℤ) ≤ (m ε : ℤ) := Nat.cast_nonneg _
    have hx : (0 : ℤ) ≤ l.2 + (m ε : ℤ) := by omega
    refine ⟨hx, ?_⟩
    have h3 : (0 : ℤ) ≤ 3 * (l.2 + (m ε : ℤ)) := by omega
    exact (Int.le_toNat (n := m ε) h3).mpr (by omega)

end HodgeAtoms
