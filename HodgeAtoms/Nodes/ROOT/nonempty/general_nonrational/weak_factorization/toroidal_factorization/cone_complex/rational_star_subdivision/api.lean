module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision

/-!
# API for rational star subdivisions

The unfolding equations of the rational star subdivision of one fan and of a cobordism, and the
description of the center of a cobordism subdivision by restriction to the minimal supporting cell.
-/

public section

namespace HodgeAtoms

universe u

/-- The unfolding equation of the rational star subdivision of one fan. -/
theorem isFanRationalStarSubdivision_iff {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ Φ' : TauCeti.Toric.Fan i} {σ : PointedCone ℝ V} {v : V} :
    IsFanRationalStarSubdivision Φ Φ' σ v ↔
      σ ∈ Φ.cones ∧ v ∈ σ ∧
      (∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ) ∧
      (∃ n : N, ∃ k : ℕ, k ≠ 0 ∧ i n = (k : ℝ) • v) ∧
      (v = 0 → Φ' = Φ) ∧
      (v ≠ 0 → Φ'.cones =
        {C | C ∈ Φ.cones ∧ ¬ σ ≤ C} ∪
          {C | ∃ τ ∈ Φ.cones, σ ≤ τ ∧ ∃ γ : PointedCone ℝ V, γ.IsFaceOf τ ∧ ¬ σ ≤ γ ∧
            C = γ ⊔ PointedCone.hull ℝ {v}}) := by rfl

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}
  {B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c)}

/-- The unfolding equation of the rational star subdivision at a cone in its minimal supporting
cell. -/
theorem isRationalStarSubdivisionAt_iff {c₀ : K.Cell}
    {δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)} {v : (K.rays c₀ → ℝ) × ℝ} :
    B.IsRationalStarSubdivisionAt B' c₀ δ v ↔
      (∀ r : K.rays c₀, ∃ w ∈ δ, 0 < w.1 r) ∧
      (∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
        IsFanRationalStarSubdivision (B.fan c) (B' c)
          (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v)) ∧
      ∀ c : K.Cell, ¬ K.faceLE c₀ c → B' c = B.fan c := by rfl

/-- The unfolding equation of the rational star subdivision at a cone in any cell. -/
theorem isRationalStarSubdivision_iff {a : K.Cell}
    {σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)} {v : (K.rays a → ℝ) × ℝ} :
    B.IsRationalStarSubdivision B' a σ v ↔
      ∃ (c₀ : K.Cell) (h : K.rays c₀ ⊆ K.rays a) (δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ))
        (v₀ : (K.rays c₀ → ℝ) × ℝ),
        K.faceLE c₀ a ∧
        (∀ r : K.rays a, r.1 ∈ K.rays c₀ ↔ ∃ w ∈ σ, 0 < w.1 r) ∧
        δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
        (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v₀ = v ∧
        B.IsRationalStarSubdivisionAt B' c₀ δ v₀ := by rfl

/-- The cone and the vector over the minimal supporting cell are the restrictions of the given
ones. -/
theorem IsRationalStarSubdivision.exists_restrict {a : K.Cell}
    {σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)} {v : (K.rays a → ℝ) × ℝ}
    (H : B.IsRationalStarSubdivision B' a σ v) :
    ∃ (c₀ : K.Cell) (h : K.rays c₀ ⊆ K.rays a), K.faceLE c₀ a ∧
      (∀ r : K.rays a, r.1 ∈ K.rays c₀ ↔ ∃ w ∈ σ, 0 < w.1 r) ∧
      B.IsRationalStarSubdivisionAt B' c₀
        (σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))
        ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v) := by
  obtain ⟨c₀, h, δ, v₀, hle, hr, rfl, rfl, hB⟩ := H
  have key : ∀ w : (K.rays c₀ → ℝ) × ℝ,
      (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id w) = w := by
    intro w
    refine Prod.ext (funext fun r => ?_) rfl
    exact (Set.inclusion_injective h).extend_apply w.1 0 r
  refine ⟨c₀, h, hle, hr, ?_⟩
  rw [key]
  convert hB
  ext w
  simp only [PointedCone.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rwa [key]
  · exact fun hw => ⟨_, ⟨w, hw, rfl⟩, key w⟩

end ConeComplex.Cobordism

end HodgeAtoms
