module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion

@[expose] public section

open CategoryTheory
open scoped DirectSum

universe u v

namespace HodgeAtoms.BlowupCoefficientRings

/-- Assemble a degreewise family of `R`-linear maps between compatible quotient sequences
that preserves scalar sequences and coordinatewise homogeneous products into a morphism
in `AlgCat R` between the corresponding degreewise graded completions. -/
@[blueprint "degreewise_completion_alg_hom"]
noncomputable def degreewiseCompletionAlgHom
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
        d₂.coordinatewiseProduct u v (f u x) (f v y)) :
    degreewiseBulkCoordinateCompletion d₁ ⟶ degreewiseBulkCoordinateCompletion d₂ := by
  letI : ∀ w : ℤ, AddCommGroup ↥((d₁.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : ∀ w : ℤ, AddCommGroup ↥((d₂.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : DirectSum.GRing (fun w => ↥((d₁.quotientTower w).lim)) := d₁.sequenceGRing
  letI : DirectSum.GRing (fun w => ↥((d₂.quotientTower w).lim)) := d₂.sequenceGRing
  letI : DirectSum.GAlgebra R (fun w => ↥((d₁.quotientTower w).lim)) := d₁.sequenceGAlgebra
  letI : DirectSum.GAlgebra R (fun w => ↥((d₂.quotientTower w).lim)) := d₂.sequenceGAlgebra
  let onComponent (w : ℤ) : (d₁.quotientTower w).lim →ₗ[R]
      (⨁ i : ℤ, ↥((d₂.quotientTower i).lim)) :=
    (DirectSum.lof R ℤ (fun i => ↥((d₂.quotientTower i).lim)) w).comp (f w)
  refine AlgCat.ofHom (DirectSum.toAlgebra R _ onComponent ?_ ?_)
  · change DirectSum.of (fun w => ↥((d₂.quotientTower w).lim)) 0
        (f 0 (d₁.scalarSequence 1)) =
      DirectSum.of (fun w => ↥((d₂.quotientTower w).lim)) 0 (d₂.scalarSequence 1)
    rw [hscalar 1]
  · intro i j x y
    change DirectSum.of (fun w => ↥((d₂.quotientTower w).lim)) (i + j)
        (f (i + j) (d₁.coordinatewiseProduct i j x y)) =
      DirectSum.of (fun w => ↥((d₂.quotientTower w).lim)) i (f i x) *
        DirectSum.of (fun w => ↥((d₂.quotientTower w).lim)) j (f j y)
    rw [DirectSum.of_mul_of]
    exact congrArg (DirectSum.of (fun w => ↥((d₂.quotientTower w).lim)) (i + j)) (hmul i j x y)

end HodgeAtoms.BlowupCoefficientRings
