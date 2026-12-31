module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

namespace HodgeAtoms.Stack

/-- A linear map between finitely supported function modules is surjective when it maps some
basis vector to a nonzero scalar multiple of each target basis vector. -/
@[blueprint "finsupp_linear_map_surjective_from_generator_scalars"]
theorem finsuppLinearMap_surjective_from_generator_scalars {α β : Type*}
    (f : (α →₀ ℚ) →ₗ[ℚ] (β →₀ ℚ))
    (h : ∀ b : β, ∃ a : α, ∃ c : ℚ, c ≠ 0 ∧
      f (Finsupp.single a (1 : ℚ)) = c • Finsupp.single b (1 : ℚ)) :
    Function.Surjective f := by
  classical
  let a : β → α := fun b => Classical.choose (h b)
  let c : β → ℚ := fun b => Classical.choose (Classical.choose_spec (h b))
  have hc : ∀ b, c b ≠ 0 := fun b => (Classical.choose_spec (Classical.choose_spec (h b))).1
  have hf : ∀ b, f (Finsupp.single (a b) (1 : ℚ)) =
      c b • Finsupp.single b (1 : ℚ) :=
    fun b => (Classical.choose_spec (Classical.choose_spec (h b))).2
  let g : β → (α →₀ ℚ) := fun b => (c b)⁻¹ • Finsupp.single (a b) (1 : ℚ)
  let s : (β →₀ ℚ) →ₗ[ℚ] (α →₀ ℚ) := Finsupp.linearCombination ℚ g
  have hcomp : f.comp s = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro b r
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change f (s (Finsupp.single b r)) = Finsupp.single b r
    dsimp only [s]
    rw [Finsupp.linearCombination_single]
    dsimp [g]
    rw [map_smul, map_smul, hf b]
    simp [hc b]
  intro y
  refine ⟨s y, ?_⟩
  simpa using congrArg (fun L : (β →₀ ℚ) →ₗ[ℚ] (β →₀ ℚ) => L y) hcomp

end HodgeAtoms.Stack
