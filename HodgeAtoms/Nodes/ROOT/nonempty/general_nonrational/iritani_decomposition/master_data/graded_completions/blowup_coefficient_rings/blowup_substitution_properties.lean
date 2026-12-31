module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

namespace HodgeAtoms.BlowupCoefficientRings

local notation "Lattice[" A "]" => (A × (Fin 3 → ℤ))

private theorem cone_sup_decomp {A : Type} [AddCommGroup A]
    (Q : AddSubmonoid A) (g₁ g₂ : A) {x : A}
    (hx : x ∈ Q ⊔ AddSubmonoid.closure {g₁} ⊔ AddSubmonoid.closure {g₂}) :
    ∃ (q : Q) (α β : ℕ), x = q.1 + α • g₁ + β • g₂ := by
  rw [AddSubmonoid.mem_sup] at hx
  rcases hx with ⟨y, hy, z₂, hz₂, rfl⟩
  rw [AddSubmonoid.mem_sup] at hy
  rcases hy with ⟨q, hq, z₁, hz₁, rfl⟩
  rw [AddSubmonoid.mem_closure_singleton] at hz₁ hz₂
  rcases hz₁ with ⟨α, rfl⟩
  rcases hz₂ with ⟨β, rfl⟩
  exact ⟨⟨q, hq⟩, α, β, rfl⟩

/-- The substitution is injective on lattice exponents when s is positive. Its
curve-coordinate component lands in Q for both blowup cones. -/
@[blueprint "blowup_substitution_properties"]
theorem blowupSubstitutionProperties {A : Type} [AddCommGroup A]
    (s : ℕ) (hs : 0 < (s : ℤ)) (Q : AddSubmonoid Lattice[A])
    (hQ : ∀ q ∈ Q, q.2 2 = 0)
    (h₁ : (0, ![1, -1, 0]) ∈ Q) (h₂ : (0, ![0, 1, 0]) ∈ Q) :
    let π := (blowupSubstitutionCoordinates A s).1
    let ν := (blowupSubstitutionCoordinates A s).2
    Function.Injective (fun c => (π c, ν c)) ∧
    (∀ c ∈ Q ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])}, π c ∈ Q) ∧
    (∀ c ∈ Q ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])}, π c ∈ Q) := by
  intro π ν
  have fixed (q : Lattice[A]) (hq : q ∈ Q) : π q = q := by
    have hm := hQ q hq
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · rfl
    · change q.2 1 + q.2 2 = q.2 1
      rw [hm, add_zero]
    · exact hm.symm
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have hp : π a = π b := congrArg Prod.fst h
    have hn : (s : ℤ) * a.2 2 = (s : ℤ) * b.2 2 := congrArg Prod.snd h
    have hm : a.2 2 = b.2 2 := mul_left_cancel₀ (ne_of_gt hs) hn
    have hfst := congrArg (fun c : Lattice[A] => c.1) hp
    change a.1 = b.1 at hfst
    have hx := congrArg (fun c : Lattice[A] => c.2 0) hp
    change a.2 0 = b.2 0 at hx
    refine Prod.ext hfst ?_
    funext i
    fin_cases i
    · exact hx
    · have hl : a.2 1 + a.2 2 = b.2 1 + b.2 2 :=
        congrArg (fun c : Lattice[A] => c.2 1) hp
      change a.2 1 = b.2 1
      omega
    · exact hm
  · intro c hc
    obtain ⟨q, α, β, rfl⟩ := cone_sup_decomp Q (0, ![1, 0, -1]) (0, ![0, -1, 1]) hc
    have hα : π (0, ![1, 0, -1]) = (0, ![1, -1, 0]) := rfl
    have hβ : π (0, ![0, -1, 1]) = 0 := Prod.ext rfl (by funext i; fin_cases i <;> rfl)
    rw [map_add, map_add, map_nsmul, map_nsmul, fixed q.1 q.2, hα, hβ, nsmul_zero, add_zero]
    exact Q.add_mem q.2 (Q.nsmul_mem h₁ α)
  · intro c hc
    obtain ⟨q, α, β, rfl⟩ := cone_sup_decomp Q (0, ![0, 1, -1]) (0, ![0, 0, 1]) hc
    have hα : π (0, ![0, 1, -1]) = 0 := Prod.ext rfl (by funext i; fin_cases i <;> rfl)
    have hβ : π (0, ![0, 0, 1]) = (0, ![0, 1, 0]) := rfl
    rw [map_add, map_add, map_nsmul, map_nsmul, fixed q.1 q.2, hα, hβ, nsmul_zero, add_zero]
    exact Q.add_mem q.2 (Q.nsmul_mem h₂ β)

end HodgeAtoms.BlowupCoefficientRings
