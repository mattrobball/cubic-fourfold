module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic

@[expose] public section

open Set Topology

namespace HodgeAtoms

/-- Semialgebraic stacks over a base CAD whose cell closures are unions of base cells.
For each `B ⊆ closure C`, one surjection on section indices gives the limits
of the sections over `C` at every point of `B`. -/
@[blueprint "boundary_matching_semialgebraic_stacks"]
structure BoundaryMatchingSemialgebraicStacks {n : ℕ} (𝒟 : Set (Set (Fin n → ℝ)))
    (k : Set (Fin n → ℝ) → ℕ) (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ) : Prop where
  base_cad : TauCeti.IsCAD n 𝒟
  stack : ∀ C ∈ 𝒟, TauCeti.IsSemialgebraicStack C (θ C)
  frontier : ∀ C ∈ 𝒟, ∀ B ∈ 𝒟, (B ∩ closure C).Nonempty → B ⊆ closure C
  /-- The limit is taken on the subtype `C` by pulling back ambient neighborhoods. -/
  limits : ∀ C ∈ 𝒟, ∀ B ∈ 𝒟, B ⊆ closure C →
    ∃ σ : Fin (k C) → Fin (k B), Function.Surjective σ ∧
      ∀ i (x : B), Filter.Tendsto (θ C i) (Filter.comap Subtype.val (𝓝 x.val))
        (𝓝 (θ B (σ i) x))

end HodgeAtoms
