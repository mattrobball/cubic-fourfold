module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion

@[expose] public section

open scoped DirectSum

universe u v w'

namespace HodgeAtoms

/-- For a degreewise graded completion `⨁ w, lim_n P_w ⧸ K w n`, a level `n` and an `R`-linear map
`f : P → N` vanishing on `J n`, the `R`-linear map sending `x` to the sum over `w` of `f` applied to
(a representative of) the level-`n` class of the degree-`w` component of `x`. -/
noncomputable def degreewiseCompletionLevelLift
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
    {N : Type w'} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N) (hf : ∀ x ∈ J n, f x = 0) :
    degreewiseBulkCoordinateCompletion q →ₗ[R] N :=
  DirectSum.toModule R ℤ N fun w =>
    TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n (f ∘ₗ (G w).subtype)
      (fun y hy => hf y ((q.kernel_iff w n y).mp hy)) ∘ₗ (q.quotientTower w).limπ n

end HodgeAtoms
