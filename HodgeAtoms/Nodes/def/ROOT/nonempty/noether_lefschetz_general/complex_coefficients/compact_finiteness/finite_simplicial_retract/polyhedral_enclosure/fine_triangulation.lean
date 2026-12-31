module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffineRelativeMesh
import TauCeti.Analysis.Convex.SimplicialComplex.Barycentric
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Normed.Affine.Centroid
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Arbitrarily fine finite triangulations of a Euclidean simplex

For any edge in the centroid subdivision, one endpoint is the centroid of an old
simplex containing both endpoints. The centroid radius bound therefore bounds every
edge. Iteration gives arbitrarily small mesh.
-/

public section

/-- A finite Euclidean complex admits a finite subdivision whose face diameters
shrink by the uniform ambient-dimensional factor. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.polyhedral_enclosure.fine_triangulation.one_step_mesh_contraction"]
theorem HodgeAtoms.exists_finite_subdivision_mesh_contraction
    (n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (d : ℝ) (hd : 0 ≤ d)
    (hdiam : ∀ σ ∈ K.faces,
      Metric.diam (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin n)))) ≤ d) :
    ∃ T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      T.faces.Finite ∧ T.space = K.space ∧
      (∀ τ ∈ T.faces, ∃ σ ∈ K.faces,
        convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin n))) ⊆
          convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ τ ∈ T.faces,
        Metric.diam (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin n)))) ≤
          ((n : ℝ) / (n + 1)) * d) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let : Finite K.faces := hK
  obtain ⟨T, hspace, _, hparent, hlf⟩ :=
    K.exists_subdivision_centroid_mem (locallyFinite_of_finite _)
  have hc : IsCompact T.space :=
    hspace.symm ▸ Geometry.SimplicialComplex.isCompact_space_of_finite hK
  have hinc (τ : Finset E) (hτ : τ ∈ T.faces) :
      ∃ σ ∈ K.faces, σ.centroid ℝ id ∈ τ ∧
        convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E) := by
    obtain ⟨σ, hσ, hcent, hi⟩ := hparent τ hτ
    refine ⟨σ, hσ, hcent, ?_⟩
    intro x hx
    have hv := convex_convexHull ℝ (τ : Set E)
    obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty hv).mpr ⟨x, hx⟩
    have hseg : openSegment ℝ c x ⊆ convexHull ℝ (σ : Set E) :=
      ((hv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hc
        (subset_intrinsicClosure hx)).trans hi).trans intrinsicInterior_subset
    apply closure_minimal hseg (σ.finite_toSet.isClosed_convexHull ℝ)
    rw [closure_openSegment]
    exact right_mem_segment ℝ c x
  refine ⟨T, Geometry.SimplicialComplex.finite_faces_of_isCompact_space hlf hc, hspace, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨σ, hσ, _, h⟩ := hinc τ hτ
    exact ⟨σ, hσ, h⟩
  · intro τ hτ
    rw [convexHull_diam]
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    have hedge : ({x, y} : Finset E) ∈ T.faces := by
      apply T.down_closed hτ
      · exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
      · exact Finset.insert_nonempty _ _
    obtain ⟨σ, hσ, hcent, hsub⟩ := hinc {x, y} hedge
    have hcard : σ.card ≤ n + 1 := by
      have h := AffineIndependent.card_le_finrank_succ (K.indep hσ)
      have h' := h.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      simpa only [E, Fintype.card_coe, finrank_euclideanSpace_fin] using h'
    have hp : 1 ≤ σ.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ)
    have hfactor : 1 - (σ.card : ℝ)⁻¹ ≤ (n : ℝ) / (n + 1) := by
      have hpos : (σ.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
      calc
        _ = ((σ.card - 1 : ℕ) : ℝ) / σ.card := by
          rw [Nat.cast_sub hp, Nat.cast_one, sub_div, div_self hpos, one_div]
        _ ≤ _ := AlgebraicTopology.Singular.card_sub_div_card_le_barycentricContractionFactor
          n 1 σ.card le_rfl hp hcard
    have hb : convexHull ℝ (σ : Set E) ⊆
        Metric.closedBall (σ.centroid ℝ id) ((n : ℝ) / (n + 1) * d) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      intro z hz
      rw [Metric.mem_closedBall, dist_comm]
      refine (Finset.dist_centroid_apply_le (p := id) (s := σ) (j := z) ?_ hz).trans
        (mul_le_mul_of_nonneg_right hfactor hd)
      intro w hw
      exact (Metric.dist_le_diam_of_mem (σ.finite_toSet.isCompact_convexHull ℝ).isBounded
        (subset_convexHull ℝ _ (Finset.mem_of_mem_erase hw))
        (subset_convexHull ℝ _ hz)).trans (hdiam σ hσ)
    have hxy : (({x, y} : Finset E) : Set E) ⊆
        Metric.closedBall (σ.centroid ℝ id) ((n : ℝ) / (n + 1) * d) :=
      (subset_convexHull ℝ _).trans (hsub.trans hb)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcent
    rcases hcent with h | h
    · exact (dist_comm x y).le.trans (h ▸ Metric.mem_closedBall.mp
        (hxy (show y ∈ (({x, y} : Finset E) : Set E) by simp)))
    · exact h ▸ Metric.mem_closedBall.mp
        (hxy (show x ∈ (({x, y} : Finset E) : Set E) by simp))

/-- Every affine-independent Euclidean simplex has a finite geometric triangulation
with all closed-face diameters strictly below any prescribed positive real number. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.polyhedral_enclosure.fine_triangulation"]
theorem HodgeAtoms.exists_fine_triangulation
    (n : ℕ) (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (hv : AffineIndependent ℝ v) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      T.faces.Finite ∧ T.space = convexHull ℝ (Set.range v) ∧
      ∀ σ ∈ T.faces,
        Metric.diam (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin n)))) < ε := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image v
  have hs : (s : Set (EuclideanSpace ℝ (Fin n))) = Set.range v := by
    simp [s]
  have hsi : AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin n)) := by
    exact hv.range.mono hs.subset
  let K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) :=
    Geometry.SimplicialComplex.ofErase {t | t ⊆ s}
      (fun t ht => hsi.mono ht)
      (fun _ _ htu hu => htu.trans hu)
      (fun t ht u hu => (hsi.convexHull_inter ht hu).symm.subset)
  have hKfaces (t : Finset (EuclideanSpace ℝ (Fin n))) :
      t ∈ K.faces ↔ t ⊆ s ∧ t ≠ ∅ := by
    simp [K, Geometry.SimplicialComplex.ofErase]
  have hKfinite : K.faces.Finite := by
    apply s.powerset.finite_toSet.subset
    intro t ht
    exact Finset.mem_powerset.mpr ((hKfaces t).mp ht).1
  have hsne : s ≠ ∅ := by
    exact Finset.ne_empty_iff_nonempty.mpr ⟨v 0, by simp [s]⟩
  have hKspace : K.space = convexHull ℝ (Set.range v) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨t, ht, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
      apply convexHull_mono (s := (t : Set (EuclideanSpace ℝ (Fin n)))) _ hx
      rw [← hs]
      exact (hKfaces t).mp ht |>.1
    · rw [← hs]
      exact Geometry.SimplicialComplex.convexHull_subset_space ((hKfaces s).mpr ⟨Finset.Subset.refl s, hsne⟩)
  let D : ℝ := Metric.diam (convexHull ℝ (Set.range v)) + 1
  have hD : 0 < D := by
    dsimp [D]
    linarith [Metric.diam_nonneg (s := convexHull ℝ (Set.range v))]
  have hbounded : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
    isBounded_convexHull.mpr (Set.finite_range v).isBounded
  have hKdiam : ∀ t ∈ K.faces,
      Metric.diam (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin n)))) ≤ D := by
    intro t ht
    have hsub := Geometry.SimplicialComplex.convexHull_subset_space ht
    rw [hKspace] at hsub
    exact (Metric.diam_mono hsub hbounded).trans (by dsimp [D]; linarith)
  let q : ℝ := (n : ℝ) / (n + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hiter : ∀ k : ℕ,
      ∃ T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
        T.faces.Finite ∧ T.space = convexHull ℝ (Set.range v) ∧
        ∀ t ∈ T.faces,
          Metric.diam (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin n)))) ≤ q ^ k * D := by
    intro k
    induction k with
    | zero =>
        exact ⟨K, hKfinite, hKspace, by simpa using hKdiam⟩
    | succ k ih =>
        obtain ⟨T, hTf, hTs, hTd⟩ := ih
        obtain ⟨U, hUf, hUs, _, hUd⟩ :=
          HodgeAtoms.exists_finite_subdivision_mesh_contraction n T hTf
            (q ^ k * D) (mul_nonneg (pow_nonneg hq k) hD.le) hTd
        refine ⟨U, hUf, hUs.trans hTs, ?_⟩
        intro t ht
        simpa only [pow_succ', mul_assoc] using hUd t ht
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hD) hq1
  obtain ⟨T, hTf, hTs, hTd⟩ := hiter k
  refine ⟨T, hTf, hTs, fun t ht => (hTd t ht).trans_lt ?_⟩
  exact (lt_div_iff₀ hD).mp hk
