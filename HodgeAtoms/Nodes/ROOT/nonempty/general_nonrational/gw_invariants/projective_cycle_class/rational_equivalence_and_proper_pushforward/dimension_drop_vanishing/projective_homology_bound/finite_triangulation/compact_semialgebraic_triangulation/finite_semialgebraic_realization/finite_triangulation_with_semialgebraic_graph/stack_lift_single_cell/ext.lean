module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Convex.Function.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftExt {n N0 : ℕ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    {L0 K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {σfun : ∀ (C : Set (Fin n → ℝ)), C ∈ 𝒟 → ∀ (B : Set (Fin n → ℝ)), B ∈ 𝒟 →
      B ⊆ closure C → Fin (k C) → Fin (k B)}
    {cellOf : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))), τ ∈ L0.faces → Set (Fin n → ℝ)}
    {bpS : K0.space → (Fin n → ℝ)}
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hL0space : L0.space = K0.space)
    (hbpScont : Continuous bpS)
    (hcellOf_spec : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      cellOf τ hτ ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
          bpS x ∈ cellOf τ hτ)
    (hσlim : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (i : Fin (k C)) (x : B),
      Tendsto (θ C i) (comap Subtype.val (𝓝 x.val))
        (𝓝 (θ B (σfun C hC B hB hsub i) x)))
    (hIntDense : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces),
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) ⊆
        closure (intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))) :
    ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      ∃ F : EuclideanSpace ℝ (Fin N0) → ℝ,
        ContinuousOn F (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        (∀ x : K0.space,
          (hx : x.val ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) →
          F x.val = θ (cellOf t ht)
            (σfun D hD (cellOf t ht) (hcellOf_spec t ht).1 hBD i)
            ⟨bpS x, (hcellOf_spec t ht).2 x hx⟩) ∧
        ∀ (x : K0.space) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
          (hsub : B ⊆ closure (cellOf t ht)) (hxB : bpS x ∈ B)
          (hxhull : x.val ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
          F x.val = θ B
            (σfun (cellOf t ht) (hcellOf_spec t ht).1 B hB hsub
              (σfun D hD (cellOf t ht) (hcellOf_spec t ht).1 hBD i)) ⟨bpS x, hxB⟩ := by
  classical
  intro t ht D hD hBD i
  set B0 := cellOf t ht with hB0def
  have hB0 : B0 ∈ 𝒟 := (hcellOf_spec t ht).1
  have hB0prop : ∀ x : K0.space,
      x.val ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) →
        bpS x ∈ B0 := (hcellOf_spec t ht).2
  set j0 := σfun D hD B0 hB0 hBD i with hj0def
  have hspace : ∀ y : ↥(intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))),
      y.val ∈ K0.space := by
    intro y
    have hmem := L0.convexHull_subset_space ht (intrinsicInterior_subset y.property)
    rwa [hL0space] at hmem
  have hspaceHull : ∀ b : ↥(convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      b.val ∈ K0.space := by
    intro b
    have hmem := L0.convexHull_subset_space ht b.property
    rwa [hL0space] at hmem
  have htne : (t : Set (EuclideanSpace ℝ (Fin N0))).Nonempty := by
    obtain ⟨v, hv⟩ := L0.nonempty_of_mem_faces ht
    exact ⟨v, hv⟩
  have hhullne : (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).Nonempty := by
    obtain ⟨v, hv⟩ := htne
    exact ⟨v, subset_convexHull ℝ _ hv⟩
  have hclsub := hIntDense t ht
  -- The inclusion of the open simplex into the closed one is dense inducing.
  have hintsub : intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))
      ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) := intrinsicInterior_subset
  have hdi_ind : IsInducing (Set.inclusion hintsub) := by
    rw [isInducing_iff_nhds]
    intro a
    rw [IsInducing.subtypeVal.nhds_eq_comap a,
      IsInducing.subtypeVal.nhds_eq_comap (Set.inclusion hintsub a), comap_comap,
      show (Subtype.val ∘ Set.inclusion hintsub) = Subtype.val from funext fun y => rfl]
  have hdi_dense : DenseRange (Set.inclusion hintsub) := by
    intro b
    rw [closure_subtype]
    have himg : Subtype.val '' Set.range (Set.inclusion hintsub) =
        intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) := by
      ext y
      constructor
      · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
        exact w.property
      · intro hy
        exact ⟨Set.inclusion hintsub ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rw [himg]
    exact hclsub b.property
  set di : IsDenseInducing (Set.inclusion hintsub) := ⟨hdi_ind, hdi_dense⟩ with hdidef
  -- The section pulled back to the open simplex.
  set f0 : ↥(intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) → ℝ :=
    fun y => θ B0 j0 ⟨bpS ⟨y.val, hspace y⟩, hB0prop ⟨y.val, hspace y⟩ y.property⟩ with hf0def
  have hf0cont : Continuous f0 := by
    rw [hf0def]
    exact ((hstack.stack B0 hB0).continuous j0).comp
      ((hbpScont.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  -- Limits of the pulled-back section at every point of the closed simplex.
  have htend : ∀ (b : ↥(convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (hsub : B ⊆ closure B0)
      (hxB : bpS ⟨b.val, hspaceHull b⟩ ∈ B),
      Tendsto f0 (comap (Set.inclusion hintsub) (𝓝 b))
        (𝓝 (θ B (σfun B0 hB0 B hB hsub j0) ⟨bpS ⟨b.val, hspaceHull b⟩, hxB⟩)) := by
    intro b B hB hsub hxB
    have hψ : Tendsto (fun y : ↥(intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
        => (⟨y.val, hspace y⟩ : K0.space))
        (comap (Set.inclusion hintsub) (𝓝 b)) (𝓝 ⟨b.val, hspaceHull b⟩) := by
      rw [tendsto_subtype_rng]
      exact (continuous_subtype_val.tendsto b).comp Filter.map_comap_le
    have h2 : Tendsto (fun y : ↥(intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
        => (⟨bpS ⟨y.val, hspace y⟩, hB0prop ⟨y.val, hspace y⟩ y.property⟩ : B0))
        (comap (Set.inclusion hintsub) (𝓝 b))
        (comap Subtype.val (𝓝 (bpS ⟨b.val, hspaceHull b⟩))) := by
      rw [tendsto_comap_iff]
      exact (hbpScont.tendsto _).comp hψ
    exact (hσlim B0 hB0 B hB hsub j0 ⟨bpS ⟨b.val, hspaceHull b⟩, hxB⟩).comp h2
  have hf : ∀ b : ↥(convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      ∃ c, Tendsto f0 (comap (Set.inclusion hintsub) (𝓝 b)) (𝓝 c) := by
    intro b
    obtain ⟨B, ⟨hB, hxB⟩, -⟩ := hstack.base_cad.isPartition.2 (bpS ⟨b.val, hspaceHull b⟩)
    have hmemclosure : bpS ⟨b.val, hspaceHull b⟩ ∈ closure B0 := by
      have hbSclosure : (⟨b.val, hspaceHull b⟩ : K0.space) ∈
          closure {x : K0.space | x.val ∈ intrinsicInterior ℝ
            (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))} := by
        rw [closure_subtype]
        have himgS : Subtype.val '' {x : K0.space | x.val ∈ intrinsicInterior ℝ
            (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))} =
            intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) := by
          ext y
          constructor
          · rintro ⟨x, hxS, rfl⟩
            exact hxS
          · intro hy
            have hyspace : y ∈ K0.space := by
              have hmem := L0.convexHull_subset_space ht (intrinsicInterior_subset hy)
              rwa [hL0space] at hmem
            exact ⟨⟨y, hyspace⟩, hy, rfl⟩
        rw [himgS]
        exact hclsub b.property
      have hle : bpS '' closure {x : K0.space | x.val ∈ intrinsicInterior ℝ
          (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))} ⊆ closure B0 := by
        refine (image_closure_subset_closure_image hbpScont).trans (closure_mono ?_)
        rintro y ⟨x, hxS, rfl⟩
        exact hB0prop x hxS
      exact hle ⟨⟨b.val, hspaceHull b⟩, hbSclosure, rfl⟩
    have hsub : B ⊆ closure B0 :=
      hstack.frontier B0 hB0 B hB ⟨bpS ⟨b.val, hspaceHull b⟩, hxB, hmemclosure⟩
    exact ⟨θ B (σfun B0 hB0 B hB hsub j0) ⟨bpS ⟨b.val, hspaceHull b⟩, hxB⟩,
      htend b B hB hsub hxB⟩
  refine ⟨fun x => if hx : x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))
      then di.extend f0 ⟨x, hx⟩ else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hdom : (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).domRestrict
        (fun x => if hx : x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))
          then di.extend f0 ⟨x, hx⟩ else 0) = di.extend f0 := by
      funext ⟨x, hx⟩
      simp [Set.domRestrict, hx]
    rw [hdom]
    exact di.continuous_extend hf
  · intro x hx
    have hxt : x.val ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) :=
      intrinsicInterior_subset hx
    show (if hx' : x.val ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))
      then di.extend f0 ⟨x.val, hx'⟩ else 0) = _
    rw [dif_pos hxt]
    have hval := di.extend_eq hf0cont ⟨x.val, hx⟩
    exact hval
  · intro x B hB hsub hxB hxhull
    show (if hx' : x.val ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))
      then di.extend f0 ⟨x.val, hx'⟩ else 0) = _
    rw [dif_pos hxhull]
    exact di.extend_eq_of_tendsto (htend ⟨x.val, hxhull⟩ B hB hsub hxB)

end HodgeAtoms
