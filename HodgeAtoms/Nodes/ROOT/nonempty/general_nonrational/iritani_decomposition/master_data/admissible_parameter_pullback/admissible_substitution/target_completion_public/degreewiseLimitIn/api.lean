module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewiseCompletionLevelLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api

public section

open scoped DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- A level lift of a linear map `f` sends every element in the degreewise closure of `T` into
any submodule containing the image of `T` under `f`. -/
theorem degreewiseCompletionLevelLift_mem_of_degreewiseLimitIn
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
    {N : Type} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N) (hf : ∀ x ∈ J n, f x = 0)
    (T : Submodule R P) (N₀ : Submodule R N) (hT : ∀ y ∈ T, f y ∈ N₀)
    (x : degreewiseBulkCoordinateCompletion q) (hx : degreewiseLimitIn q T x) :
    degreewiseCompletionLevelLift q n f hf x ∈ N₀ := by
  classical
  let φ : ∀ w : ℤ, (q.quotientTower w).lim →ₗ[R] N := fun w =>
    TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n (f ∘ₗ (G w).subtype)
      (fun y hy => hf y ((q.kernel_iff w n y).mp hy)) ∘ₗ (q.quotientTower w).limπ n
  have key : ∀ w, φ w (degreewiseCompletionComponent q x w) ∈ N₀ := by
    intro w
    obtain ⟨y, hyT, hy⟩ := hx w n
    change TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n (f ∘ₗ (G w).subtype)
      (fun y hy => hf y ((q.kernel_iff w n y).mp hy))
      ((q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ∈ N₀
    have hπ : (q.quotientTower w).limπ n
        (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y) =
        TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n y :=
      (TauCeti.ModuleTower.limπ_apply _ _ _).trans
        (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _)
    have he : TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n
        (f ∘ₗ (G w).subtype) (fun y hy => hf y ((q.kernel_iff w n y).mp hy))
        ((q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) = f y := by
      rw [hy, hπ]
      exact TauCeti.ModuleTower.quotientsLift_quotientsπ _ _ _ _ _ _
    rw [he]
    exact hT _ hyT
  let x' : ⨁ w : ℤ, ↥((q.quotientTower w).lim) := x
  have hsum : degreewiseCompletionLevelLift q n f hf x =
      ∑ w ∈ x'.support, φ w (x' w) := by
    change DirectSum.toModule R ℤ N φ x' = _
    rw [DirectSum.toModule, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun w _ => ?_
  have h := key w
  rwa [degreewiseCompletionComponent_eq_apply] at h

end HodgeAtoms.BlowupCoefficientRings
