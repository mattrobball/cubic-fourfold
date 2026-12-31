module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense

public section

open scoped Classical

namespace HodgeAtoms

/-- Chain rule for a diagonal bulk-free substitution: if `σ₀` sends `b_k` to `0` when
`k = j β` for some `β ∉ S` and fixes every other `b_k`, and `α ∈ S`, then
`∂_(j α) (σ₀ x) = σ₀ (∂_(j α) x)` for every `x`. This is the substitution-derivative step of
`HodgeAtoms.hodgeFixed_formalInversion_coordinateSeries`. -/
@[blueprint "HodgeAtoms.bulkDerivative_bulkFreeSubstitution_diagonal"]
theorem bulkDerivative_bulkFreeSubstitution_diagonal
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    {J : Type} (j : J → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (S : Finset J) {σ₀ : T →ₐ[ℂ] T}
    (hσ₀ : IsBulkFreeSubstitution ops σ₀
      (fun k => if ∃ α ∉ S, j α = k then 0 else b k))
    (α : J) (hα : α ∈ S) (x : T) :
    ops.bulkDerivative (j α) (σ₀ x) = σ₀ (ops.bulkDerivative (j α) x) := by
  obtain ⟨⟨hc, -, -, -, hb⟩, hfix⟩ := hσ₀
  have hkill_jα : ¬ ∃ β ∉ S, j β = j α := by
    rintro ⟨β, hβ, h⟩
    have hβα : β = α := hj h
    subst hβα
    exact hβ hα
  have hσb : ∀ k, σ₀ (b k) = if ∃ β ∉ S, j β = k then 0 else b k := fun k => hb k
  let G : Set T :=
    {y : T | (∀ k, ops.bulkDerivative k y = 0) ∧ ops.parity y = y} ∪ Set.range b
  have hParityAll : ∀ y ∈ Algebra.adjoin ℂ G,
      ops.parity (σ₀ y) = σ₀ (ops.parity y) := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro y hy
      rcases hy with ⟨hzero, hfixy⟩ | hy
      · rw [hfix y hzero, hfixy]
        exact (hfix y hzero).symm
      · obtain ⟨k, rfl⟩ := hy
        by_cases hkill : ∃ β ∉ S, j β = k
        · have h0 : σ₀ (b k) = 0 := by rw [hσb k]; simp [hkill]
          rw [h0]
          simp [ops.parity_b, h0]
        · have hbk : σ₀ (b k) = b k := by rw [hσb k]; simp [hkill]
          rw [hbk, ops.parity_b, map_smul, hbk]
    · intro r
      simp
    · intro y z _ _ hy hz
      simp only [map_add, hy, hz]
    · intro y z _ _ hy hz
      simp only [map_mul, hy, hz]
  have hDerivativeAll : ∀ y ∈ Algebra.adjoin ℂ G,
      ops.bulkDerivative (j α) (σ₀ y) = σ₀ (ops.bulkDerivative (j α) y) := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro y hy
      rcases hy with ⟨hzero, -⟩ | hy
      · rw [hfix y hzero]
        simp [hzero]
      · obtain ⟨k, rfl⟩ := hy
        by_cases hk : k = j α
        · subst hk
          have hbk : σ₀ (b (j α)) = b (j α) := by rw [hσb]; simp [hkill_jα]
          rw [hbk]
          simp [ops.bulkDerivative_b, hbk]
        · have hD : ops.bulkDerivative (j α) (b k) = 0 := by
            simp [ops.bulkDerivative_b, Ne.symm hk]
          rw [hD, map_zero]
          by_cases hkill : ∃ β ∉ S, j β = k
          · have h0 : σ₀ (b k) = 0 := by rw [hσb k]; simp [hkill]
            rw [h0]
            simp
          · have hbk : σ₀ (b k) = b k := by rw [hσb k]; simp [hkill]
            rw [hbk, hD]
    · intro r
      have hD1 : ∀ k, ops.bulkDerivative k (1 : T) = 0 := by
        intro k
        have hmul := ops.bulkDerivative_mul k (1 : T) 1
        have hcancel : ops.bulkDerivative k (1 : T) + 0 =
            ops.bulkDerivative k (1 : T) + ops.bulkDerivative k (1 : T) := by
          simpa using hmul
        exact (add_left_cancel hcancel).symm
      simp [Algebra.algebraMap_eq_smul_one, hD1]
    · intro y z _ _ hy hz
      simp [map_add, hy, hz]
    · intro y z hy hz ihy ihz
      have hpar := hParityAll y hy
      by_cases hodd : Odd (d (j α))
      · simp [map_mul, map_add, ops.bulkDerivative_mul, hodd, ihy, ihz, hpar]
      · simp [map_mul, map_add, ops.bulkDerivative_mul, hodd, ihy, ihz]
  obtain ⟨-, -, hT2, hdense⟩ := bulkFreeCoordinatesDense ops
  haveI := hT2
  let f : T → T := fun y => ops.bulkDerivative (j α) (σ₀ y)
  let g : T → T := fun y => σ₀ (ops.bulkDerivative (j α) y)
  have hf : Continuous f := (ops.bulkDerivative_continuous (j α)).comp hc
  have hg : Continuous g := hc.comp (ops.bulkDerivative_continuous (j α))
  have hEqOn : Set.EqOn f g (Algebra.adjoin ℂ G : Set T) :=
    fun y hy => hDerivativeAll y hy
  have hEq := Continuous.ext_on hdense hf hg hEqOn
  exact congrFun hEq x

end HodgeAtoms
