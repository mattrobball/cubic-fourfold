module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement.star_side
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Faces of a simplicial cone omitting one generator

The boundary cones of the face fan of a simplicial cone in a direction `u = ∑ ρ j • gen j` are the
faces omitting a generator `gen j` with `ρ j < 0`; the maximal ones omit exactly one such generator.
The same holds after a projection for which the images of the generators satisfy one relation up to
scale, when the coefficients of the omitted generators agree.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V W ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W] [Fintype ι]
  {i : N →+ V} {s κ γ : PointedCone ℝ V} {gen : ι → V} {ρ : ι → ℝ} {u : V}

omit [Fintype ι] in
/-- The image of a cone spanned by a subfamily. -/
theorem map_hull_image (f : V →ₗ[ℝ] W) (S : Set ι) :
    (PointedCone.hull ℝ (gen '' S)).map f = PointedCone.hull ℝ ((fun j => f (gen j)) '' S) := by
  simp only [PointedCone.map, PointedCone.hull, Submodule.map_span, Set.image_image]
  rfl

/-- The boundary cones of the face fan of a simplicial cone in the direction `∑ ρ j • gen j` are the
faces omitting a generator with negative coefficient. -/
theorem mem_fanBoundaryCones_ofCone_iff (hi : IsIntegralLattice i) (hst : IsToricCone i s)
    (hg : LinearIndependent ℝ gen) (hs : s = PointedCone.hull ℝ (Set.range gen))
    (hu : u = ∑ j, ρ j • gen j) :
    κ ∈ fanBoundaryCones (Fan.ofCone hi hst) u ↔ κ.IsFaceOf s ∧ ∃ j, ρ j < 0 ∧ gen j ∉ κ := by
  have hself : s.IsFaceOf s := PointedCone.IsFaceOf.refl s
  have hmem : ∀ F, F ∈ (Fan.ofCone hi hst).cones ↔ F.IsFaceOf s := fun F =>
    Fan.mem_ofCone_cones hi hst
  refine (mem_star_boundary_iff (Φ := Fan.ofCone hi hst) (fun F hF => ?_) hg hs
    (fun F => ⟨fun hF => ⟨s, (hmem s).2 hself, hself, (hmem F).1 hF⟩, ?_⟩)
    hu).trans (and_congr_left' (hmem κ))
  · have hF' : F.IsFaceOf s := (hmem F).1 hF
    have h1 := PointedCone.Face.eq_hull_image (⟨F, hF'⟩ : s.Face) hs
    change F = _ at h1
    rw [h1]
    refine PointedCone.IsSimplicial.hull (Set.toFinite _) ?_
    exact (hg.linearIndepOn_id (v := gen)).mono (Set.image_subset_range _ _)
  · rintro ⟨Γ, hΓ, -, hF⟩
    exact (hmem F).2 (hF.trans ((hmem Γ).1 hΓ))

/-- A generator does not lie in the cone of the other generators. -/
theorem gen_notMem_hull_omit (hg : LinearIndependent ℝ gen) (j : ι) :
    gen j ∉ PointedCone.hull ℝ (gen '' {k | k ≠ j}) := by
  classical
  intro h
  have h0 := coord_eq_zero_of_mem_hull_image hg _ h (ξ := Pi.single j 1)
    (by simp [Pi.single_apply]) j (fun h => h rfl)
  simp at h0

omit [Fintype ι] in
/-- A face omitting a generator lies in the cone of the other generators. -/
theorem le_hull_omit (hs : s = PointedCone.hull ℝ (Set.range gen)) (hκ : κ.IsFaceOf s) {j : ι}
    (hj : gen j ∉ κ) : κ ≤ PointedCone.hull ℝ (gen '' {k | k ≠ j}) := by
  have h1 := PointedCone.Face.eq_hull_image (⟨κ, hκ⟩ : s.Face) hs
  change κ = _ at h1
  rw [h1]
  refine Submodule.span_mono (Set.image_mono fun k hk => ?_)
  rintro rfl
  exact hj hk

/-- The maximal faces omitting a generator indexed by `S` omit exactly one generator. -/
theorem maximal_omit_iff (hg : LinearIndependent ℝ gen)
    (hs : s = PointedCone.hull ℝ (Set.range gen)) {S : Set ι} {Q : Set (PointedCone ℝ V)}
    (hQ : ∀ κ, κ ∈ Q ↔ κ.IsFaceOf s ∧ ∃ j ∈ S, gen j ∉ κ) :
    Maximal (fun δ => δ ∈ Q) γ ↔ ∃ j ∈ S, γ = PointedCone.hull ℝ (gen '' {k | k ≠ j}) := by
  have hmem : ∀ j ∈ S, PointedCone.hull ℝ (gen '' {k | k ≠ j}) ∈ Q := fun j hj =>
    (hQ _).2 ⟨PointedCone.isFaceOf_hull_image hg hs _, j, hj, gen_notMem_hull_omit hg j⟩
  constructor
  · rintro ⟨h, hmax⟩
    obtain ⟨hf, j, hj, hjγ⟩ := (hQ _).1 h
    have hle := le_hull_omit hs hf hjγ
    exact ⟨j, hj, le_antisymm hle (hmax (hmem j hj) hle)⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨hmem j hj, fun κ hκ hle => ?_⟩
    obtain ⟨hf, j', hj', hjκ⟩ := (hQ _).1 hκ
    have hjj : j = j' := by
      by_contra h
      exact hjκ (hle (Submodule.subset_span ⟨j', fun h' => h h'.symm, rfl⟩))
    subst hjj
    exact le_hull_omit hs hf hjκ

/-- If the vectors `x j` satisfy one relation up to scale, with coefficients `ρ j`, then no
`x j` lies in the cone of the others when another one has the same coefficient. -/
theorem notMem_hull_omit_of_relation {x : ι → W}
    (huniq : ∀ a : ι → ℝ, ∑ j, a j • x j = 0 → ∃ t : ℝ, ∀ j, a j = t * ρ j) {j j' : ι}
    (hjj : j ≠ j') (hρj : ρ j = ρ j') : x j' ∉ PointedCone.hull ℝ (x '' {k | k ≠ j'}) := by
  classical
  intro h
  obtain ⟨c, hc, hc0, hsum⟩ := PointedCone.mem_hull_image_iff_sum.1 h
  obtain ⟨t, ht⟩ := huniq (fun k => c k - if k = j' then 1 else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib, hsum, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self])
  have h1 := ht j'
  have h2 := ht j
  rw [hc j' (fun h => h rfl), ite_eq_left rfl] at h1
  rw [ite_eq_right hjj, hρj, ← h1] at h2
  have h3 := hc0 j
  linarith

/-- The maximal projections of faces omitting a generator indexed by `S`, when the projected
generators satisfy one relation up to scale and the coefficients in `S` agree. -/
theorem maximal_map_omit_iff (hg : LinearIndependent ℝ gen)
    (hs : s = PointedCone.hull ℝ (Set.range gen)) {S : Set ι} {Q : Set (PointedCone ℝ V)}
    (hQ : ∀ κ, κ ∈ Q ↔ κ.IsFaceOf s ∧ ∃ j ∈ S, gen j ∉ κ) (f : V →ₗ[ℝ] W)
    (huniq : ∀ a : ι → ℝ, ∑ j, a j • f (gen j) = 0 → ∃ t : ℝ, ∀ j, a j = t * ρ j)
    (hS : ∀ j ∈ S, ∀ j' ∈ S, ρ j = ρ j') {γ : PointedCone ℝ W} :
    Maximal (fun δ => δ ∈ (fun κ : PointedCone ℝ V => κ.map f) '' Q) γ ↔
      ∃ j ∈ S, γ = (PointedCone.hull ℝ (gen '' {k | k ≠ j})).map f := by
  have hmem : ∀ j ∈ S, PointedCone.hull ℝ (gen '' {k | k ≠ j}) ∈ Q := fun j hj =>
    (hQ _).2 ⟨PointedCone.isFaceOf_hull_image hg hs _, j, hj, gen_notMem_hull_omit hg j⟩
  constructor
  · rintro ⟨⟨κ, hκ, rfl⟩, hmax⟩
    obtain ⟨hf, j, hj, hjκ⟩ := (hQ _).1 hκ
    have hle : κ.map f ≤ (PointedCone.hull ℝ (gen '' {k | k ≠ j})).map f :=
      Submodule.map_mono (le_hull_omit hs hf hjκ)
    exact ⟨j, hj, le_antisymm hle (hmax ⟨_, hmem j hj, rfl⟩ hle)⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨_, hmem j hj, rfl⟩, ?_⟩
    rintro _ ⟨κ, hκ, rfl⟩ hle
    obtain ⟨hf, j', hj', hjκ⟩ := (hQ _).1 hκ
    have hle' : κ.map f ≤ (PointedCone.hull ℝ (gen '' {k | k ≠ j'})).map f :=
      Submodule.map_mono (le_hull_omit hs hf hjκ)
    have hjj : j = j' := by
      by_contra h
      refine notMem_hull_omit_of_relation huniq h (hS j hj j' hj') ?_
      rw [← map_hull_image]
      exact hle' (hle ⟨gen j', Submodule.subset_span ⟨j', fun h' => h h'.symm, rfl⟩, rfl⟩)
    subst hjj
    exact hle'

end HodgeAtoms
