module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewiseCompletionLevelLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom

public section

open scoped DirectSum

universe u v w'

namespace HodgeAtoms

/-- If the degree components of `x` vanish outside `w`, and the linear map `f` sends the degree-`w`
part of `P` into a submodule `S₀`, then the level lift of `f` sends `x` into `S₀`. -/
theorem degreewiseCompletionLevelLift_mem_of_component
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
    {N : Type w'} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N) (hf : ∀ x ∈ J n, f x = 0)
    (x : degreewiseBulkCoordinateCompletion q) (w : ℤ)
    (hvan : ∀ u : ℤ, u ≠ w → degreewiseCompletionComponent q x u = 0)
    (S₀ : Submodule R N) (hS : ∀ y ∈ G w, f y ∈ S₀) :
    degreewiseCompletionLevelLift q n f hf x ∈ S₀ := by
  have hx : x = degreewiseCompletionOf q w (degreewiseCompletionComponent q x w) := by
    apply DFinsupp.ext
    intro u
    show (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from x) u =
      (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from
        degreewiseCompletionOf q w (degreewiseCompletionComponent q x w)) u
    by_cases hu : u = w
    · rw [show degreewiseCompletionOf q w (degreewiseCompletionComponent q x w) =
          DirectSum.of (fun j => ↥((q.quotientTower j).lim)) w
            (degreewiseCompletionComponent q x w) from DirectSum.lof_eq_of R ℤ _ w _,
        ← degreewiseCompletionComponent_eq_apply, hu, DirectSum.of_eq_same]
    · rw [show degreewiseCompletionOf q w (degreewiseCompletionComponent q x w) =
          DirectSum.of (fun j => ↥((q.quotientTower j).lim)) w
            (degreewiseCompletionComponent q x w) from DirectSum.lof_eq_of R ℤ _ w _,
        ← degreewiseCompletionComponent_eq_apply, hvan u hu,
        DirectSum.of_eq_of_ne w u _ hu]
  obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep q n w (degreewiseCompletionComponent q x w)
  have h := (congrArg (degreewiseCompletionLevelLift q n f hf) hx).trans
    (degreewiseCompletionLevelLift_of q n f hf w _ g hg)
  rw [h]
  exact hS _ g.2

end HodgeAtoms
