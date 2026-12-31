module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_mul
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_one

@[expose] public noncomputable section

open scoped DirectSum

universe u v w

namespace HodgeAtoms

variable {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
  (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
  {N : Type w} [Ring N] [Algebra R N]









/-- A map of algebras `f : P → N` vanishing on `J n` induces a map of algebras from the degreewise
completion to `N`. -/
@[blueprint "degreewise_completion_level_alg_hom"]
def degreewiseCompletionLevelAlgHom (f : P →ₐ[R] N) (hf : ∀ x ∈ J n, f x = 0) :
    degreewiseBulkCoordinateCompletion q →ₐ[R] N :=
  AlgHom.ofLinearMap (degreewiseCompletionLevelLift q n f.toLinearMap hf)
    (degreewiseCompletionLevelLift_one q n f hf) (degreewiseCompletionLevelLift_mul q n f hf)

end HodgeAtoms
