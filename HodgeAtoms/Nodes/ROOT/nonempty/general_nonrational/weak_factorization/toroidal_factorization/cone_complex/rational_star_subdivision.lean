module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism

/-!
# Rational star subdivision of a cobordism

The star subdivision of one fan at a rational vector in the relative interior of one of its cones
(Wlodarczyk, Definition 2.3.3), and the simultaneous star subdivision of the face-compatible fans
of a simplicial cobordism over all cofaces of the minimal supporting cell of the cone
(Definitions 4.3.1-2 and 4.11.5). At the zero vector the subdivision is the identity.
-/

public section

namespace HodgeAtoms

universe u

/-- The fan `Φ'` is the rational star subdivision of the fan `Φ` at the vector `v` in the relative
interior of the cone `σ`. Here `σ` is a cone of `Φ`, and `v` is rational and lies in `σ` and in no
proper face of `σ`. For `v = 0` the fan is unchanged. For `v ≠ 0` the cones of `Φ'` are the cones of
`Φ` not containing `σ` and the cones `γ + ℝ_{≥0} v`, where `γ` is a face of a cone of `Φ` containing
`σ` and `γ` does not contain `σ`. -/
def IsFanRationalStarSubdivision {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ Φ' : TauCeti.Toric.Fan i) (σ : PointedCone ℝ V) (v : V) : Prop :=
  σ ∈ Φ.cones ∧ v ∈ σ ∧
  (∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ) ∧
  (∃ n : N, ∃ k : ℕ, k ≠ 0 ∧ i n = (k : ℝ) • v) ∧
  (v = 0 → Φ' = Φ) ∧
  (v ≠ 0 → Φ'.cones =
    {C | C ∈ Φ.cones ∧ ¬ σ ≤ C} ∪
      {C | ∃ τ ∈ Φ.cones, σ ≤ τ ∧ ∃ γ : PointedCone ℝ V, γ.IsFaceOf τ ∧ ¬ σ ≤ γ ∧
        C = γ ⊔ PointedCone.hull ℝ {v}})

/-- The family of fans `B'` is the rational star subdivision of the simplicial cobordism `B` at the
vector `v` in the relative interior of the cone `δ` in its minimal supporting cell `c₀`. Every base
coordinate of `c₀` is positive somewhere on `δ`. In each cell `c` having `c₀` as a face, the fan of
`B'` is the star subdivision of the fan of `B` at the images of `δ` and `v` under extension of the
base coordinates by zero. In every other cell the fan is unchanged. -/
def ConeComplex.Cobordism.IsRationalStarSubdivisionAt {K : ConeComplex.{u}} (B : K.Cobordism)
    (B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c)) (c₀ : K.Cell)
    (δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) (v : (K.rays c₀ → ℝ) × ℝ) : Prop :=
  (∀ r : K.rays c₀, ∃ w ∈ δ, 0 < w.1 r) ∧
  (∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
    IsFanRationalStarSubdivision (B.fan c) (B' c)
      (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v)) ∧
  ∀ c : K.Cell, ¬ K.faceLE c₀ c → B' c = B.fan c

/-- The family of fans `B'` is the rational star subdivision `v·B` of the simplicial cobordism `B` at
the vector `v` in the relative interior of the cone `σ` in a cell `a`. The minimal supporting cell
`c₀` is the face of `a` whose rays are those with base coordinate positive somewhere on `σ`. The
cone `σ` and the vector `v` are the images of a cone `δ` and a vector `v₀` over `c₀` (so `v₀` is the
restriction of `v` to the coordinates of `c₀`), and `B'` is the subdivision of `B` at `δ` and `v₀` in
the cofaces of `c₀`. The case of a single fan is `IsFanRationalStarSubdivision`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision"]
def ConeComplex.Cobordism.IsRationalStarSubdivision {K : ConeComplex.{u}} (B : K.Cobordism)
    (B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c)) (a : K.Cell)
    (σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (v : (K.rays a → ℝ) × ℝ) : Prop :=
  ∃ (c₀ : K.Cell) (h : K.rays c₀ ⊆ K.rays a) (δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ))
    (v₀ : (K.rays c₀ → ℝ) × ℝ),
    K.faceLE c₀ a ∧
    (∀ r : K.rays a, r.1 ∈ K.rays c₀ ↔ ∃ w ∈ σ, 0 < w.1 r) ∧
    δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
    (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v₀ = v ∧
    B.IsRationalStarSubdivisionAt B' c₀ δ v₀

end HodgeAtoms
