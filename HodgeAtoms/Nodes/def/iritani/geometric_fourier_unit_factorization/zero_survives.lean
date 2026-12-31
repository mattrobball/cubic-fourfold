module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public section
namespace HodgeAtoms

/-- Every element of a monoid with two adjoined generators is the sum of an element of the
monoid and natural multiples of the two generators. -/
@[blueprint "mem_sup_two_closures"]
theorem mem_sup_two_closures {G : Type*} [AddCommGroup G] {Q : AddSubmonoid G} {g h v : G}
    (hv : v ∈ Q ⊔ AddSubmonoid.closure {g} ⊔ AddSubmonoid.closure {h}) :
    ∃ q ∈ Q, ∃ a b : ℕ, q + a • g + b • h = v := by
  rw [AddSubmonoid.mem_sup] at hv
  obtain ⟨y, hy, z, hz, rfl⟩ := hv
  rw [AddSubmonoid.mem_sup] at hy
  obtain ⟨q, hq, z', hz', rfl⟩ := hy
  rw [AddSubmonoid.mem_closure_singleton] at hz hz'
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨a, rfl⟩ := hz'
  exact ⟨q, hq, a, b, rfl⟩

/-- Zero survives in the source chamber. -/
@[blueprint "source_chamber_zero_survives"]
theorem source_chamber_zero_survives {N : Type*} [AddCommGroup N]
    (Q : AddSubmonoid (N × (Fin 3 → ℤ))) (h2 : ∀ q ∈ Q, q.2 2 = 0) (h0 : ∀ q ∈ Q, 0 ≤ q.2 0)
    (hQ : ∀ q ∈ Q, ∀ d ∈ Q, q + d = 0 → d = 0) :
    (0 : N × (Fin 3 → ℤ)) - (0, ![0, -1, 1]) ∉ Q ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} ∧
      ∀ d ∈ Q, d ≠ 0 → (0 : N × (Fin 3 → ℤ)) - d ∉ Q ⊔
        AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔ AddSubmonoid.closure {(0, ![0, -1, 1])} := by
  refine ⟨fun hv => ?_, fun d hd hd0 hv => hd0 ?_⟩
  · obtain ⟨q, hq, a, b, h⟩ := mem_sup_two_closures hv
    have e0 := congrFun (congrArg Prod.snd h) 0
    have e2 := congrFun (congrArg Prod.snd h) 2
    have := h2 q hq
    have := h0 q hq
    simp at e0 e2
    omega
  · obtain ⟨q, hq, a, b, h⟩ := mem_sup_two_closures hv
    have e0 := congrFun (congrArg Prod.snd h) 0
    have e2 := congrFun (congrArg Prod.snd h) 2
    have := h2 q hq
    have := h0 q hq
    have := h2 d hd
    have := h0 d hd
    simp at e0 e2
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    refine hQ q hq d hd ?_
    simp only [zero_smul, add_zero, zero_sub] at h
    rw [h, neg_add_cancel]

/-- Zero survives in the blowup chamber. -/
@[blueprint "blowup_chamber_zero_survives"]
theorem blowup_chamber_zero_survives {N : Type*} [AddCommGroup N]
    (Q : AddSubmonoid (N × (Fin 3 → ℤ))) (E : N × (Fin 3 → ℤ) →+ ℝ) (hE : ∀ q ∈ Q, q ≠ 0 → 0 < E q)
    (h3 : 0 < E (0, ![0, 1, -1])) (h4 : 0 ≤ E (0, ![0, 0, 1])) :
    (0 : N × (Fin 3 → ℤ)) - (0, ![0, 1, -1]) ∉ Q ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])} ∧
      ∀ d ∈ Q, d ≠ 0 → (0 : N × (Fin 3 → ℤ)) - d ∉ Q ⊔
        AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])} := by
  have hnn : ∀ v ∈ Q ⊔ AddSubmonoid.closure {((0, ![0, 1, -1]) : N × (Fin 3 → ℤ))} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])}, 0 ≤ E v := by
    intro v hv
    obtain ⟨q, hq, a, b, rfl⟩ := mem_sup_two_closures hv
    have hq0 : 0 ≤ E q := by
      by_cases hq' : q = 0
      · rw [hq', map_zero]
      · exact (hE q hq hq').le
    rw [map_add, map_add, map_nsmul, map_nsmul]
    exact add_nonneg (add_nonneg hq0 (nsmul_nonneg h3.le a)) (nsmul_nonneg h4 b)
  refine ⟨fun hv => ?_, fun d hd hd0 hv => ?_⟩
  · have h1 := hnn _ hv
    rw [map_sub, map_zero] at h1
    linarith
  · have h1 := hnn _ hv
    have := hE d hd hd0
    rw [map_sub, map_zero] at h1
    linarith

end HodgeAtoms
