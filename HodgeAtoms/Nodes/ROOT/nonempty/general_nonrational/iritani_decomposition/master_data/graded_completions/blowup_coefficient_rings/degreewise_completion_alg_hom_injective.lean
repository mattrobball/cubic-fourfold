module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom

@[expose] public section

open scoped DirectSum

universe u v

namespace HodgeAtoms.BlowupCoefficientRings

/-- If every degreewise `R`-linear map `f w` is injective, then the induced morphism
`degreewiseCompletionAlgHom d₁ d₂ f hscalar hmul` between degreewise graded completions
is injective. -/
@[blueprint "degreewise_completion_alg_hom_injective"]
theorem degreewiseCompletionAlgHom_injective
    {R : Type v} [CommRing R]
    {P₁ : Type u} [Ring P₁] [Algebra R P₁]
    {G₁ : ℤ → Submodule R P₁}
    {K₁ : ∀ w : ℤ, ℕ → Submodule R (G₁ w)} {J₁ : ℕ → Ideal P₁}
    {alg_mem₁ : ∀ a : R, algebraMap R P₁ a ∈ G₁ 0}
    {hmul₁ : ∀ a b (x : G₁ a) (y : G₁ b), (x : P₁) * (y : P₁) ∈ G₁ (a + b)}
    (d₁ : QuotientComponentProductData G₁ K₁ J₁ alg_mem₁ hmul₁)
    {P₂ : Type u} [Ring P₂] [Algebra R P₂]
    {G₂ : ℤ → Submodule R P₂}
    {K₂ : ∀ w : ℤ, ℕ → Submodule R (G₂ w)} {J₂ : ℕ → Ideal P₂}
    {alg_mem₂ : ∀ a : R, algebraMap R P₂ a ∈ G₂ 0}
    {hmul₂ : ∀ a b (x : G₂ a) (y : G₂ b), (x : P₂) * (y : P₂) ∈ G₂ (a + b)}
    (d₂ : QuotientComponentProductData G₂ K₂ J₂ alg_mem₂ hmul₂)
    (f : ∀ w : ℤ, (d₁.quotientTower w).lim →ₗ[R] (d₂.quotientTower w).lim)
    (hscalar : ∀ c : R, f 0 (d₁.scalarSequence c) = d₂.scalarSequence c)
    (hmul : ∀ (u v : ℤ) (x : (d₁.quotientTower u).lim) (y : (d₁.quotientTower v).lim),
      f (u + v) (d₁.coordinatewiseProduct u v x y) =
        d₂.coordinatewiseProduct u v (f u x) (f v y))
    (hinj : ∀ w : ℤ, Function.Injective (f w)) :
    Function.Injective (degreewiseCompletionAlgHom d₁ d₂ f hscalar hmul) := by
  let F := (degreewiseCompletionAlgHom d₁ d₂ f hscalar hmul).hom.toLinearMap
  change Function.Injective F
  have hF : F = DirectSum.lmap (R := R) f := by
    apply DirectSum.linearMap_ext R
    intro i
    apply LinearMap.ext
    intro x
    change DirectSum.toModule R ℤ _
      (fun w => (DirectSum.lof R ℤ (fun j => ↥((d₂.quotientTower j).lim)) w).comp (f w))
      (DirectSum.lof R ℤ (fun j => ↥((d₁.quotientTower j).lim)) i x) =
        DirectSum.lmap (R := R) f (DirectSum.lof R ℤ (fun j => ↥((d₁.quotientTower j).lim)) i x)
    simp only [DirectSum.toModule_lof, DirectSum.lmap_lof, LinearMap.comp_apply]
  rw [hF]
  exact (DirectSum.lmap_injective f).mpr hinj

end HodgeAtoms.BlowupCoefficientRings
