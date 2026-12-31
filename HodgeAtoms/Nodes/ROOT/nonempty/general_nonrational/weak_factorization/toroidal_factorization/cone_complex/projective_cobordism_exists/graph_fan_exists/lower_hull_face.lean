module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Geometry.Convex.Cone.Pointed
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Topology.Algebra.Order.Field

/-!
# Lower faces of vectors with heights on a coordinate face

Let `x i` be finitely many vectors of `V` with heights `ω i`, and let `g` be a linear form which is
nonnegative on them. Let `y j` be vectors of `V'` with heights `ω' j`, and let `e : V' → V` be linear
with a retraction `ρ`, such that the `e (y j)` are the `x i` with `g (x i) = 0`, with the same
heights. The cones spanned by the tight vectors of the admissible forms for `y` are then the
restrictions of those for `x` on which `g` vanishes.
-/

public section

namespace HodgeAtoms

open Filter Topology

variable {V V' ι ι' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [Finite ι] {x : ι → V} {ω : ι → ℝ} {y : ι' → V'} {ω' : ι' → ℝ}
  {ρ : V →ₗ[ℝ] V'} {e : V' →ₗ[ℝ] V} {g : V →ₗ[ℝ] ℝ}

/-- An admissible form for `x` restricts to an admissible form for `y`, and a point of the cone of
its tight vectors at which `g` vanishes restricts to a point of the cone of the tight vectors of the
restriction. -/
theorem admissible_restrict (hρ : ∀ v, ρ (e v) = v) (hg : ∀ i, 0 ≤ g (x i))
    (hy : ∀ j, ∃ i, x i = e (y j) ∧ ω i = ω' j)
    (hx : ∀ i, g (x i) = 0 → ∃ j, x i = e (y j) ∧ ω i = ω' j)
    {m : V →ₗ[ℝ] ℝ} (hm : ∀ i, m (x i) ≤ ω i) :
    (∀ j, m.comp e (y j) ≤ ω' j) ∧
      ∀ p ∈ PointedCone.hull ℝ (x '' {i | m (x i) = ω i}), g p = 0 →
        ρ p ∈ PointedCone.hull ℝ (y '' {j | m.comp e (y j) = ω' j}) ∧ e (ρ p) = p := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun j => ?_, fun p hp hgp => ?_⟩
  · obtain ⟨i, h1, h2⟩ := hy j
    rw [LinearMap.comp_apply, ← h1, ← h2]
    exact hm i
  · obtain ⟨a, ha0, ha, rfl⟩ := PointedCone.mem_hull_image_iff_sum.1 hp
    have h1 : ∑ i, a i * g (x i) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul] using hgp
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (ha i) (hg i)).1 h1
    have h3 : ∑ i, a i • x i ∈ (PointedCone.hull ℝ
        (y '' {j | m.comp e (y j) = ω' j})).map e := by
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : a i = 0
      · rw [hi, zero_smul]
        exact zero_mem _
      · obtain ⟨j, hj, hj'⟩ := hx i ((mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_left hi)
        have ht : m (x i) = ω i := by_contra fun h => hi (ha0 i h)
        refine PointedCone.smul_mem _ (ha i) (PointedCone.mem_map.2 ⟨y j, ?_, hj.symm⟩)
        refine PointedCone.subset_hull (Set.mem_image_of_mem y ?_)
        change m (e (y j)) = ω' j
        rw [← hj, ← hj', ht]
    obtain ⟨q, hq, hqp⟩ := PointedCone.mem_map.1 h3
    rw [← hqp, hρ]
    exact ⟨hq, rfl⟩

/-- An admissible form for `y` extends to an admissible form for `x` whose tight vectors are the
images of the tight vectors for `y`. -/
theorem exists_admissible_extend (hρ : ∀ v, ρ (e v) = v) (hg : ∀ i, 0 ≤ g (x i))
    (hge : ∀ v, g (e v) = 0) (hy : ∀ j, ∃ i, x i = e (y j) ∧ ω i = ω' j)
    (hx : ∀ i, g (x i) = 0 → ∃ j, x i = e (y j) ∧ ω i = ω' j)
    {m' : V' →ₗ[ℝ] ℝ} (hm' : ∀ j, m' (y j) ≤ ω' j) :
    ∃ m : V →ₗ[ℝ] ℝ, (∀ i, m (x i) ≤ ω i) ∧
      x '' {i | m (x i) = ω i} = e '' (y '' {j | m' (y j) = ω' j}) := by
  have hev : ∀ᶠ C : ℝ in atTop, ∀ i, 0 < g (x i) → m' (ρ (x i)) - C * g (x i) < ω i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases h : 0 < g (x i)
    · refine (eventually_gt_atTop ((m' (ρ (x i)) - ω i) / g (x i))).mono fun C hC _ => ?_
      rw [div_lt_iff₀ h] at hC
      linarith
    · exact Filter.Eventually.of_forall fun C h' => absurd h' h
  obtain ⟨C, hC⟩ := hev.exists
  have hval : ∀ v, (m'.comp ρ - C • g) v = m' (ρ v) - C * g v := fun v => rfl
  have hvale : ∀ v, (m'.comp ρ - C • g) (e v) = m' v := fun v => by
    rw [hval, hρ, hge, mul_zero, sub_zero]
  refine ⟨m'.comp ρ - C • g, fun i => ?_, ?_⟩
  · rcases (hg i).eq_or_lt with h | h
    · obtain ⟨j, hj, hj'⟩ := hx i h.symm
      rw [hj, hvale, hj']
      exact hm' j
    · exact (hC i h).le
  · ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h0 : g (x i) = 0 := by
        by_contra h
        exact (hC i ((hg i).lt_of_ne' h)).ne hi
      obtain ⟨j, hj, hj'⟩ := hx i h0
      refine ⟨y j, Set.mem_image_of_mem y ?_, hj.symm⟩
      have hi' : (m'.comp ρ - C • g) (x i) = ω i := hi
      rwa [hj, hvale, hj'] at hi'
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      obtain ⟨i, h1, h2⟩ := hy j
      rw [← h1]
      refine Set.mem_image_of_mem x ?_
      change (m'.comp ρ - C • g) (x i) = ω i
      rw [h1, hvale, h2]
      exact hj

/-- The cones of the tight vectors for `y` are the restrictions of those for `x` on which `g`
vanishes. -/
theorem lowerFaceCones_restrict (hρ : ∀ v, ρ (e v) = v) (hg : ∀ i, 0 ≤ g (x i))
    (hge : ∀ v, g (e v) = 0) (hy : ∀ j, ∃ i, x i = e (y j) ∧ ω i = ω' j)
    (hx : ∀ i, g (x i) = 0 → ∃ j, x i = e (y j) ∧ ω i = ω' j) :
    {κ' : PointedCone ℝ V' | ∃ m' : V' →ₗ[ℝ] ℝ, (∀ j, m' (y j) ≤ ω' j) ∧
        κ' = PointedCone.hull ℝ (y '' {j | m' (y j) = ω' j})} =
      (fun κ => κ.map ρ) '' {κ : PointedCone ℝ V |
        (∃ m : V →ₗ[ℝ] ℝ, (∀ i, m (x i) ≤ ω i) ∧
          κ = PointedCone.hull ℝ (x '' {i | m (x i) = ω i})) ∧ ∀ p ∈ κ, g p = 0} := by
  ext κ'
  constructor
  · rintro ⟨m', hm', rfl⟩
    obtain ⟨m, hm, hmt⟩ := exists_admissible_extend hρ hg hge hy hx hm'
    have h1 : PointedCone.hull ℝ (x '' {i | m (x i) = ω i}) =
        (PointedCone.hull ℝ (y '' {j | m' (y j) = ω' j})).map e := by
      rw [hmt]
      exact (Submodule.map_span (e.restrictScalars {c : ℝ // 0 ≤ c}) _).symm
    refine ⟨_, ⟨⟨m, hm, rfl⟩, fun p hp => ?_⟩, ?_⟩
    · rw [h1] at hp
      obtain ⟨q, -, rfl⟩ := PointedCone.mem_map.1 hp
      exact hge q
    · change PointedCone.map ρ _ = _
      rw [h1, PointedCone.map_map]
      have h2 : ρ.comp e = LinearMap.id := LinearMap.ext hρ
      rw [h2, PointedCone.map_id]
  · rintro ⟨_, ⟨⟨m, hm, rfl⟩, hκ⟩, rfl⟩
    obtain ⟨h1, h2⟩ := admissible_restrict hρ hg hy hx hm
    refine ⟨m.comp e, h1, le_antisymm ?_ ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := PointedCone.mem_map.1 hq
      exact (h2 p hp (hκ p hp)).1
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, h3, h4⟩ := hy j
      refine PointedCone.mem_map.2 ⟨x i, PointedCone.subset_hull (Set.mem_image_of_mem x ?_), ?_⟩
      · change m (x i) = ω i
        rw [h3, h4]
        exact hj
      · rw [h3, hρ]

end HodgeAtoms
