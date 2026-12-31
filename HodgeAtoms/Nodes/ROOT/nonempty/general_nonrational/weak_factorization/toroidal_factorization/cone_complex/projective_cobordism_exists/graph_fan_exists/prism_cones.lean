module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Algebra.Order.Pi
public import TauCeti.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.LinearAlgebra.StdBasis

/-!
# Cones spanned by generators of a prism

A cone spanned by graph vectors `(u a, ψ (u a))` over one cone `σ` and by vectors `(e_r, 0)` lies in
the prism cone over `σ` and the positive orthant. If it lies in the graph of `ψ` it is spanned by
graph vectors, and if it lies at height zero it is spanned by unit vectors.
-/

public section

namespace HodgeAtoms

variable {A R : Type*} [Fintype R] [DecidableEq R] {u : A → R → ℝ} {ψ : (R → ℝ) → ℝ}
  {T : Set (A ⊕ R)}

omit [Fintype R] [DecidableEq R] in
private theorem map_fst_hull (B : Set ((R → ℝ) × ℝ)) :
    (PointedCone.hull ℝ B).map (LinearMap.fst ℝ (R → ℝ) ℝ) =
      PointedCone.hull ℝ ((LinearMap.fst ℝ (R → ℝ) ℝ) '' B) :=
  Submodule.map_span ((LinearMap.fst ℝ (R → ℝ) ℝ).restrictScalars {c : ℝ // 0 ≤ c}) _

omit [Fintype R] in
/-- A cone spanned by graph vectors over `σ` and unit vectors at height zero lies in the prism cone
over `σ` and the positive orthant. -/
theorem hull_prismGen_le {σ : PointedCone ℝ (R → ℝ)} (hT : ∀ a, .inl a ∈ T → u a ∈ σ) :
    PointedCone.hull ℝ (Sum.elim (fun a => (u a, ψ (u a))) (fun r =>
        ((Pi.single r 1 : R → ℝ), (0 : ℝ))) '' T) ≤
      PointedCone.hull ℝ ((fun v => (v, ψ v)) '' (σ : Set (R → ℝ)) ∪
        (fun v => (v, (0 : ℝ))) '' (PointedCone.positive ℝ (R → ℝ) : Set (R → ℝ))) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨a | r, hj, rfl⟩
  · exact Or.inl ⟨u a, hT a hj, rfl⟩
  · exact Or.inr ⟨Pi.single r 1, (PointedCone.mem_positive ℝ _).2
      (Pi.single_nonneg.2 zero_le_one), rfl⟩

omit [Fintype R] in
/-- A cone spanned by generators of the prism which lies in the graph of `ψ` projects to the cone
spanned by some of the vectors `u a`. -/
theorem map_fst_hull_prismGen_of_graph (hneg : ∀ v, 0 ≤ v → v ≠ 0 → ψ v < 0)
    (h : ∀ p ∈ PointedCone.hull ℝ (Sum.elim (fun a => (u a, ψ (u a))) (fun r =>
        ((Pi.single r 1 : R → ℝ), (0 : ℝ))) '' T), p.2 = ψ p.1) :
    (PointedCone.hull ℝ (Sum.elim (fun a => (u a, ψ (u a))) (fun r =>
        ((Pi.single r 1 : R → ℝ), (0 : ℝ))) '' T)).map (LinearMap.fst ℝ (R → ℝ) ℝ) =
      PointedCone.hull ℝ (u '' {a | .inl a ∈ T}) := by
  rw [map_fst_hull]
  refine congrArg _ ?_
  ext v
  constructor
  · rintro ⟨_, ⟨a | r, hj, rfl⟩, rfl⟩
    · exact ⟨a, hj, rfl⟩
    · have h1 := h _ (PointedCone.subset_hull (Set.mem_image_of_mem _ hj))
      change (0 : ℝ) = ψ (Pi.single r 1) at h1
      exact absurd h1 (hneg _ (Pi.single_nonneg.2 zero_le_one) fun h2 => by
        simpa using congrFun h2 r).ne'
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, Set.mem_image_of_mem _ ha, rfl⟩

/-- A cone spanned by generators of the prism which lies at height zero projects to a face of the
positive orthant. -/
theorem map_fst_hull_prismGen_of_zero (hneg : ∀ v, 0 ≤ v → v ≠ 0 → ψ v < 0) (hu0 : ∀ a, 0 ≤ u a)
    (hune : ∀ a, u a ≠ 0)
    (h : ∀ p ∈ PointedCone.hull ℝ (Sum.elim (fun a => (u a, ψ (u a))) (fun r =>
        ((Pi.single r 1 : R → ℝ), (0 : ℝ))) '' T), p.2 = 0) :
    ((PointedCone.hull ℝ (Sum.elim (fun a => (u a, ψ (u a))) (fun r =>
        ((Pi.single r 1 : R → ℝ), (0 : ℝ))) '' T)).map (LinearMap.fst ℝ (R → ℝ) ℝ)).IsFaceOf
      (PointedCone.positive ℝ (R → ℝ)) := by
  have h1 : (LinearMap.fst ℝ (R → ℝ) ℝ) '' (Sum.elim (fun a => (u a, ψ (u a))) (fun r =>
        ((Pi.single r 1 : R → ℝ), (0 : ℝ))) '' T) =
      (fun r => (Pi.single r 1 : R → ℝ)) '' {r | .inr r ∈ T} := by
    ext v
    constructor
    · rintro ⟨_, ⟨a | r, hj, rfl⟩, rfl⟩
      · have h1 := h _ (PointedCone.subset_hull (Set.mem_image_of_mem _ hj))
        exact absurd h1 (hneg _ (hu0 a) (hune a)).ne
      · exact ⟨r, hj, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, Set.mem_image_of_mem _ hr, rfl⟩
  rw [map_fst_hull, h1]
  have hli : LinearIndependent ℝ fun r => (Pi.single r 1 : R → ℝ) := by
    simpa only [← Pi.basisFun_apply] using (Pi.basisFun ℝ R).linearIndependent
  refine PointedCone.isFaceOf_hull_image hli ?_ _
  ext v
  rw [PointedCone.mem_positive, ← Set.image_univ, PointedCone.mem_hull_image_iff_sum]
  constructor
  · intro hv
    refine ⟨v, fun r hr => absurd (Set.mem_univ r) hr, hv, ?_⟩
    funext s
    simp [Finset.sum_apply, Pi.single_apply]
  · rintro ⟨c, -, hc, rfl⟩
    intro s
    have h2 : (∑ r, c r • (Pi.single r 1 : R → ℝ)) s = c s := by
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h2]
    exact hc s

end HodgeAtoms
