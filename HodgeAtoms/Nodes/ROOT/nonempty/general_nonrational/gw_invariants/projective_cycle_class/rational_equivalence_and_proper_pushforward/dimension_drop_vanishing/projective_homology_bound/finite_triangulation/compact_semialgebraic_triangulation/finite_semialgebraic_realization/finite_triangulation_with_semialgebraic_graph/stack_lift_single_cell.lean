module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.matching_closure_triangulations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_semialgebraic_triangulation
import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
import TauCeti.Analysis.Convex.SimplicialComplex.Barycentric
import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Convex.SimplicialComplex.Map
import TauCeti.Analysis.Convex.RegionBetween
import TauCeti.Geometry.RealAlgebraic.Stack.Basic
import TauCeti.Analysis.Normed.Affine.Interpolation
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Data.Fin.Basic
import TauCeti.Analysis.Convex.Function.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.phipsi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.phipsi2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.samecell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.numbers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.domface
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.collapsecanon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.celldata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.canonconsec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.phicellcont
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.fmono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.boxfin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.kd

@[expose] public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms


/-- Lift the base triangulation over the transformed cells simultaneously.
The common vertex order makes the band triangulations agree on all faces. -/
@[blueprint "stack_lift_single_cell"]
theorem stack_lift_single_cell {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hA : IsCompact A)
    (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (𝒟 : Set (Set (Fin n → ℝ))) (k : Set (Fin n → ℝ) → ℕ)
    (θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ)
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hadapted : ∀ C ∈ 𝒟, ∀ E ∈ TauCeti.stackCells C (θ C), ∀ B ∈ insert A 𝒜,
      E ⊆ u '' (WithLp.toLp 2 ⁻¹' B) ∨ Disjoint E (u '' (WithLp.toLp 2 ⁻¹' B)))
    (hbase : HasCompatibleSemialgebraicTriangulation
      (WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A))))
      ((fun C : Set (Fin n → ℝ) => WithLp.toLp 2 '' C) '' 𝒟)) :
    let pieces : ↥𝒟 → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun D =>
      A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹' (⋃₀ TauCeti.stackCells D.val (θ D.val))
    Nonempty (MatchingClosureTriangulations pieces 𝒜) := by
  classical
  obtain ⟨N0, K0, hfin0, e0, hgraph0, hadapt0⟩ := hbase
  have hfinD : 𝒟.Finite := hstack.base_cad.finite
  haveI : Fintype ↥𝒟 := hfinD.fintype
  haveI : Fintype ↥K0.faces := hfin0.fintype
  have hlf0 : LocallyFinite fun s : K0.faces =>
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) :=
    locallyFinite_of_finite _
  obtain ⟨L0, hL0space, hL0tri, hL0cent, hlfL0⟩ :=
    Geometry.SimplicialComplex.exists_subdivision_centroid_mem K0 hlf0
  -- The base point of a point of the base complex, in `Fin n → ℝ` coordinates.
  set bpS : K0.space → (Fin n → ℝ) := fun x => WithLp.ofLp (e0 x).val with hbpS_def
  have hbpScont : Continuous bpS := by
    rw [hbpS_def]
    exact (PiLp.homeomorph 2 _).continuous.comp (continuous_subtypeVal.comp e0.continuous)
  have hbpSmem : ∀ x : K0.space,
      bpS x ∈ Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)) := by
    intro x
    obtain ⟨y, hy, hyx⟩ := (e0 x).property
    have hxy : bpS x = y := by
      show WithLp.ofLp (e0 x).val = y
      rw [← hyx]
    rw [hxy]
    exact hy
  -- Each open simplex of the subdivision lies over a unique cell of `𝒟`.
  have hcellOf : ∀ t ∈ L0.faces, ∃! B ∈ 𝒟, ∀ x : K0.space,
      x.val ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) →
        bpS x ∈ B := by
    intro t ht
    obtain ⟨s, hs, -, hint⟩ := hL0cent t ht
    have htne : (t : Set (EuclideanSpace ℝ (Fin N0))).Nonempty := by
      obtain ⟨v, hv⟩ := L0.nonempty_of_mem_faces ht
      exact ⟨v, hv⟩
    have hhullne : (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).Nonempty := by
      obtain ⟨v, hv⟩ := htne
      exact ⟨v, subset_convexHull ℝ _ hv⟩
    obtain ⟨x0, hx0int⟩ :=
      Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hhullne
    have hx0hull : x0 ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) :=
      intrinsicInterior_subset hx0int
    have hx0space : x0 ∈ K0.space := by
      have hmem := L0.convexHull_subset_space ht hx0hull
      rwa [hL0space] at hmem
    set x0S : K0.space := ⟨x0, hx0space⟩ with hx0S_def
    obtain ⟨B0, ⟨hB0D, hx0B0⟩, -⟩ := hstack.base_cad.isPartition.2 (bpS x0S)
    refine ⟨B0, ⟨hB0D, ?_⟩, ?_⟩
    · have hads := hadapt0 (WithLp.toLp 2 '' B0) (Set.mem_image_of_mem _ hB0D) s hs
      have hsub : (fun x : K0.space => (e0 x).val) ''
          {x | x.val ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))))}
          ⊆ WithLp.toLp 2 '' B0 := by
        rcases hads with hsub | hdisj
        · exact hsub
        · exfalso
          have hmem1 : (e0 x0S).val ∈ (fun x : K0.space => (e0 x).val) ''
              {x | x.val ∈ intrinsicInterior ℝ
                (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))))} :=
            ⟨x0S, hint hx0int, rfl⟩
          have hmem2 : (e0 x0S).val ∈ WithLp.toLp 2 '' B0 :=
            ⟨bpS x0S, hx0B0, WithLp.toLp_ofLp 2 _⟩
          exact (Set.disjoint_left.mp hdisj hmem1) hmem2
      intro x hxint
      have hxval : (e0 x).val ∈ WithLp.toLp 2 '' B0 := hsub ⟨x, hint hxint, rfl⟩
      obtain ⟨b, hb, hb2⟩ := hxval
      have hbx : bpS x = b := by
        show WithLp.ofLp (e0 x).val = b
        rw [← hb2]
      rw [hbx]
      exact hb
    · intro B hB
      exact (hstack.base_cad.isPartition.2 (bpS x0S)).unique
        ⟨hB.1, hB.2 x0S hx0int⟩ ⟨hB0D, hx0B0⟩
  choose cellOf hcellOf_spec using (fun t ht => (hcellOf t ht).exists)
  -- The index surjections of the boundary-matching stacks, chosen once and for all.
  have hσ : ∀ C ∈ 𝒟, ∀ B ∈ 𝒟, B ⊆ closure C → ∃ σ : Fin (k C) → Fin (k B),
      Function.Surjective σ ∧ ∀ i (x : B),
        Tendsto (θ C i) (comap Subtype.val (𝓝 x.val)) (𝓝 (θ B (σ i) x)) :=
    fun C hC B hB hsub => hstack.limits C hC B hB hsub
  choose σfun hσsurj hσlim using hσ
  -- The open simplex is dense in the closed simplex, for every face.
  have hIntDense : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces),
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) ⊆
        closure (intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) := by
    intro t ht x hx
    have htne : (t : Set (EuclideanSpace ℝ (Fin N0))).Nonempty := by
      obtain ⟨v, hv⟩ := L0.nonempty_of_mem_faces ht
      exact ⟨v, hv⟩
    have hhullne : (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).Nonempty := by
      obtain ⟨v, hv⟩ := htne
      exact ⟨v, subset_convexHull ℝ _ hv⟩
    obtain ⟨x0, hx0int⟩ :=
      Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hhullne
    have hx2 : x ∈ intrinsicClosure ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) := by
      rw [intrinsicClosure_eq_closure_inter_affineSpan]
      exact ⟨subset_closure hx, subset_affineSpan ℝ _ hx⟩
    rw [mem_closure_iff]
    intro o ho hxo
    have hseg : openSegment ℝ x0 x ⊆
        intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) :=
      (convex_convexHull ℝ _).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hx0int hx2
    have hgcont : Continuous (fun s : ℝ => s • x0 + (1 - s) • x) := by fun_prop
    have hgtend : Tendsto (fun s : ℝ => s • x0 + (1 - s) • x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hlim : Tendsto (fun s : ℝ => s • x0 + (1 - s) • x) (𝓝[>] (0 : ℝ))
          (𝓝 ((fun s : ℝ => s • x0 + (1 - s) • x) 0)) :=
        (hgcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hlim
    have hevU : ∀ᶠ s in 𝓝[>] (0 : ℝ), s • x0 + (1 - s) • x ∈ o :=
      hgtend.eventually (ho.mem_nhds hxo)
    have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)
    obtain ⟨s, hs⟩ := ((hevU.and hev1).and self_mem_nhdsWithin).exists
    obtain ⟨⟨hsU, hs1⟩, hs0⟩ := hs
    refine ⟨s • x0 + (1 - s) • x, hsU, hseg ?_⟩
    rw [mem_openSegment_iff_div]
    refine ⟨s, 1 - s, hs0, by linarith, ?_⟩
    rw [show s + (1 - s) = (1 : ℝ) by ring]
    simp
  -- Base points over a closed simplex lie in the closure of its cell.
  have hbpSclosure : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (x : K0.space), x.val ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) →
        bpS x ∈ closure (cellOf t ht) := by
    intro t ht x hx
    have hxcl : x ∈ closure {y : K0.space | y.val ∈ intrinsicInterior ℝ
        (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))} := by
      rw [closure_subtype]
      have himg : Subtype.val '' {y : K0.space | y.val ∈ intrinsicInterior ℝ
          (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))} =
          intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · intro hy
          have hyspace : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space ht (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          exact ⟨⟨y, hyspace⟩, hy, rfl⟩
      rw [himg]
      exact hIntDense t ht hx
    have hle : bpS '' closure {y : K0.space | y.val ∈ intrinsicInterior ℝ
        (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))} ⊆ closure (cellOf t ht) := by
      refine (image_closure_subset_closure_image hbpScont).trans (closure_mono ?_)
      rintro y ⟨z, hz, rfl⟩
      exact (hcellOf_spec t ht).2 z hz
    exact hle ⟨x, hxcl, rfl⟩
  -- Tower equality: the two routes of index surjections give the same limit value.
  have htower : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsubCB : B ⊆ closure C) (B' : Set (Fin n → ℝ)) (hB' : B' ∈ 𝒟)
      (hsubBB' : B' ⊆ closure B) (hsubCB' : B' ⊆ closure C) (i : Fin (k C)) (x : B'),
      θ B' (σfun C hC B' hB' hsubCB' i) x =
        θ B' (σfun B hB B' hB' hsubBB' (σfun C hC B hB hsubCB i)) x := by
    intro C hC B hB hsubCB B' hB' hsubBB' hsubCB' i x
    obtain ⟨w, hwB, hwtend⟩ := mem_closure_iff_seq_limit.mp (hsubBB' x.property)
    have hw' : Tendsto (fun m => (⟨w m, hwB m⟩ : B)) atTop
        (comap Subtype.val (𝓝 x.val)) := tendsto_comap_iff.mpr hwtend
    have hθw : Tendsto (fun m => θ B (σfun C hC B hB hsubCB i) ⟨w m, hwB m⟩) atTop
        (𝓝 (θ B' (σfun B hB B' hB' hsubBB' (σfun C hC B hB hsubCB i)) x)) :=
      (hσlim B hB B' hB' hsubBB' (σfun C hC B hB hsubCB i) x).comp hw'
    have hseqC : ∀ m, ∃ y : ℕ → C, Tendsto (fun k => (y k).val) atTop (𝓝 (w m)) ∧
        Tendsto (fun k => θ C i (y k)) atTop
          (𝓝 (θ B (σfun C hC B hB hsubCB i) ⟨w m, hwB m⟩)) := by
      intro m
      obtain ⟨u, huC, hutend⟩ := mem_closure_iff_seq_limit.mp (hsubCB (hwB m))
      refine ⟨fun k => ⟨u k, huC k⟩, hutend, ?_⟩
      exact (hσlim C hC B hB hsubCB i ⟨w m, hwB m⟩).comp (tendsto_comap_iff.mpr hutend)
    choose y hyCtend hyθtend using hseqC
    have hk : ∀ m, ∃ k, dist ((y m k).val) (w m) < 1 / (m + 1) ∧
        dist (θ C i (y m k)) (θ B (σfun C hC B hB hsubCB i) ⟨w m, hwB m⟩) < 1 / (m + 1) := by
      intro m
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (hyCtend m) (1 / (m + 1)) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (hyθtend m) (1 / (m + 1)) (by positivity)
      exact ⟨max N1 N2, hN1 _ (le_max_left _ _), hN2 _ (le_max_right _ _)⟩
    choose km hkm using hk
    set z : ℕ → (Fin n → ℝ) := fun m => (y m (km m)).val with hzdef
    have hzB : ∀ m, z m ∈ C := fun m => (y m (km m)).property
    have hztend : Tendsto z atTop (𝓝 x.val) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hwtend (ε / 2) (by linarith)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (ε / 2) (by linarith)
      refine ⟨max N1 N2, fun m hm => ?_⟩
      have hm1 : dist (w m) x.val < ε / 2 := hN1 m (le_trans (le_max_left _ _) hm)
      have hm2 : dist (1 / ((m : ℝ) + 1)) 0 < ε / 2 := hN2 m (le_trans (le_max_right _ _) hm)
      have hm2' : (1 : ℝ) / (m + 1) < ε / 2 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm2
        exact hm2
      calc dist (z m) x.val ≤ dist (z m) (w m) + dist (w m) x.val := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_trans (hkm m).1 hm2') hm1
        _ = ε := by ring
    have hθ1 : Tendsto (fun m => θ C i ⟨z m, hzB m⟩) atTop
        (𝓝 (θ B' (σfun C hC B' hB' hsubCB' i) x)) :=
      (hσlim C hC B' hB' hsubCB' i x).comp (tendsto_comap_iff.mpr hztend)
    have hdiff : Tendsto (fun m => θ C i ⟨z m, hzB m⟩ -
        θ B (σfun C hC B hB hsubCB i) ⟨w m, hwB m⟩) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun m => abs_nonneg _) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hdist := (hkm m).2
      rw [Real.dist_eq] at hdist
      exact le_of_lt hdist
    have hθ2 : Tendsto (fun m => θ C i ⟨z m, hzB m⟩) atTop
        (𝓝 (θ B' (σfun B hB B' hB' hsubBB' (σfun C hC B hB hsubCB i)) x)) := by
      simpa using (hθw.add hdiff).congr (fun m => by ring)
    exact tendsto_nhds_unique hθ1 hθ2
  -- Extended heights: each section over `D` extends continuously to a closed simplex
  -- whose open simplex lies over a subcell of `closure D`.
  have hext := stackLiftExt hstack hL0space hbpScont hcellOf_spec hσlim hIntDense
  choose Ffun hFcont hFint hFval using hext
  -- The subdivided complex has finitely many faces.
  have hL0fin : L0.faces.Finite := by
    refine Set.Finite.subset (hfin0.biUnion (fun s hs => (hL0tri s hs).2)) ?_
    intro t ht
    obtain ⟨s, hs, -, hint⟩ := hL0cent t ht
    refine Set.mem_biUnion hs ?_
    rw [Geometry.SimplicialComplex.mem_restrict_faces]
    refine ⟨ht, ?_⟩
    intro v hv
    have hv1 : v ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) :=
      subset_convexHull ℝ _ hv
    have hv2 : v ∈ closure (intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) :=
      hIntDense t ht hv1
    have hv3 : v ∈ closure (intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))))) :=
      closure_mono hint hv2
    exact closure_minimal intrinsicInterior_subset
      (Set.Finite.isCompact_convexHull ℝ (Finset.finite_toSet s)).isClosed hv3
  haveI : Fintype ↥L0.faces := hL0fin.fintype
  -- Inclusions between subtypes are inducing; the open simplex inclusion is dense.
  have hInclInd : ∀ {s t : Set (EuclideanSpace ℝ (Fin N0))} (h : s ⊆ t),
      IsInducing (Set.inclusion h) := by
    intro s t hst
    rw [isInducing_iff_nhds]
    intro a
    rw [IsInducing.subtypeVal.nhds_eq_comap a,
      IsInducing.subtypeVal.nhds_eq_comap (Set.inclusion hst a), comap_comap,
      show (Subtype.val ∘ Set.inclusion hst) = Subtype.val from funext fun y => rfl]
  have hDenseIncl : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces),
      DenseRange (Set.inclusion (intrinsicInterior_subset :
        intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))
          ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) := by
    intro t ht b
    rw [closure_subtype]
    have himg : Subtype.val '' Set.range (Set.inclusion (intrinsicInterior_subset :
        intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))
          ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) =
        intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) := by
      ext y
      constructor
      · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
        exact w.property
      · intro hy
        exact ⟨Set.inclusion _ ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rw [himg]
    exact hIntDense t ht b.property
  have hDi : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces),
      IsDenseInducing (Set.inclusion (intrinsicInterior_subset :
        intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))
          ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) :=
    fun t ht => ⟨hInclInd _, hDenseIncl t ht⟩
  -- Continuous functions agreeing (or compared) on the open simplex do so on the closed one.
  have hEqOnInt : ∀ {f g : EuclideanSpace ℝ (Fin N0) → ℝ}
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hf : ContinuousOn f (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (hg : ContinuousOn g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (h : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
        f x = g x),
      Set.EqOn f g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))) := by
    intro f g t ht hf hg h x hx
    have hc1 : Continuous ((convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).domRestrict f) :=
      continuousOn_iff_continuous_domRestrict.mp hf
    have hc2 : Continuous ((convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).domRestrict g) :=
      continuousOn_iff_continuous_domRestrict.mp hg
    have hext1 := (hDi t ht).extend_unique
      (f := (intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))).domRestrict f)
      (g := (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).domRestrict f)
      (fun a => rfl) hc1
    have hext2 := (hDi t ht).extend_unique
      (f := (intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))).domRestrict f)
      (g := (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).domRestrict g)
      (fun a => (h a.val a.property).symm) hc2
    have hfin : (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).domRestrict f =
        (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))).domRestrict g :=
      hext1.symm.trans hext2
    exact congrFun hfin ⟨x, hx⟩
  have hLeInt : ∀ {f g : EuclideanSpace ℝ (Fin N0) → ℝ}
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hf : ContinuousOn f (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (hg : ContinuousOn g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (h : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
        f x ≤ g x),
      ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))), f x ≤ g x := by
    intro f g t ht hf hg h x hx
    haveI : NeBot (𝓝[intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))] x) :=
      mem_closure_iff_clusterPt.mp (hIntDense t ht hx)
    exact le_of_tendsto_of_tendsto
      ((hf x hx).mono_left (nhdsWithin_mono x intrinsicInterior_subset))
      ((hg x hx).mono_left (nhdsWithin_mono x intrinsicInterior_subset))
      (eventually_nhdsWithin_of_forall h)
  -- Cells shrink to closures of bigger cells when passing to a face.
  have hcellMono : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      cellOf s hs ⊆ closure (cellOf t ht) := by
    intro t ht s hs hsub
    have hne : (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))).Nonempty := by
      obtain ⟨v, hv⟩ := L0.nonempty_of_mem_faces hs
      exact ⟨v, subset_convexHull ℝ _ hv⟩
    obtain ⟨x0, hx0int⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hne
    have hx0hull : x0 ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) :=
      convexHull_mono hsub (intrinsicInterior_subset hx0int)
    have hx0space : x0 ∈ K0.space := by
      have hmem := L0.convexHull_subset_space ht hx0hull
      rwa [hL0space] at hmem
    exact hstack.frontier (cellOf t ht) (hcellOf_spec t ht).1 (cellOf s hs)
      (hcellOf_spec s hs).1
      ⟨bpS ⟨x0, hx0space⟩, (hcellOf_spec s hs).2 ⟨x0, hx0space⟩ hx0int,
        hbpSclosure t ht ⟨x0, hx0space⟩ hx0hull⟩
  have hcellTrans : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D),
      cellOf s hs ⊆ closure D := by
    intro t ht s hs hsub D hD hBD
    have hcl : closure (cellOf t ht) ⊆ closure D := by
      rw [← closure_closure (s := D)]
      exact closure_mono hBD
    exact (hcellMono t ht s hs hsub).trans hcl
  -- Affine interpolants of the extended heights at the vertices.
  have haffex : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      ∃ a : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ,
        Set.EqOn (⇑a) (Ffun t ht D hD hBD i) (t : Set (EuclideanSpace ℝ (Fin N0))) :=
    fun t ht D hD hBD i => (L0.indep ht).exists_continuousAffineMap_eqOn _
  choose aff haff using haffex
  -- Extended heights restrict to the extended heights of faces.
  have hFrestrict : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (hsub : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D)
      (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (Ffun t ht D hD hBD i) (Ffun s hs D hD hBDs i)
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := by
    intro t ht s hs hsub D hD hBD hBDs i
    refine hEqOnInt s hs ((hFcont t ht D hD hBD i).mono (convexHull_mono hsub))
      (hFcont s hs D hD hBDs i) ?_
    intro x hxint
    have hxspace : x ∈ K0.space := by
      have hmem := L0.convexHull_subset_space hs (intrinsicInterior_subset hxint)
      rwa [hL0space] at hmem
    have hxhullt : x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) :=
      convexHull_mono hsub (intrinsicInterior_subset hxint)
    have hxB : bpS ⟨x, hxspace⟩ ∈ cellOf s hs := (hcellOf_spec s hs).2 ⟨x, hxspace⟩ hxint
    have hsubFront : cellOf s hs ⊆ closure (cellOf t ht) := hcellMono t ht s hs hsub
    exact (hFval t ht D hD hBD i ⟨x, hxspace⟩ (cellOf s hs) (hcellOf_spec s hs).1
        hsubFront hxB hxhullt).trans
      ((htower D hD (cellOf t ht) (hcellOf_spec t ht).1 hBD (cellOf s hs)
          (hcellOf_spec s hs).1 hsubFront hBDs i ⟨bpS ⟨x, hxspace⟩, hxB⟩).symm.trans
        (hFint s hs D hD hBDs i ⟨x, hxspace⟩ hxint).symm)
  -- A uniform bound for all extended heights.
  have hMbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : Finset (EuclideanSpace ℝ (Fin N0)))
      (ht : t ∈ L0.faces) (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
      (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) →
        |Ffun t ht D hD hBD i x| ≤ M := by
    have hper : ∀ q : Σ t : ↥L0.faces, Σ D : ↥𝒟, Fin (k D.val), ∃ C : ℝ, 0 ≤ C ∧
        ∀ (hBD : cellOf q.1.1 q.1.2 ⊆ closure q.2.1.1)
          (x : EuclideanSpace ℝ (Fin N0)),
          x ∈ convexHull ℝ (q.1.1 : Set (EuclideanSpace ℝ (Fin N0))) →
            |Ffun q.1.1 q.1.2 q.2.1.1 q.2.1.2 hBD q.2.2 x| ≤ C := by
      intro q
      by_cases hBD : cellOf q.1.1 q.1.2 ⊆ closure q.2.1.1
      · obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
          (Set.Finite.isCompact_convexHull ℝ (Finset.finite_toSet q.1.1))
          (hFcont q.1.1 q.1.2 q.2.1.1 q.2.1.2 hBD q.2.2)
        refine ⟨max C 0, le_max_right _ _, fun hBD' x hx => ?_⟩
        exact le_trans (hC x hx) (le_max_left _ _)
      · exact ⟨0, le_rfl, fun hBD' => absurd hBD' hBD⟩
    choose Bnd hBndnn hBnd using hper
    refine ⟨∑ q, Bnd q, Finset.sum_nonneg fun q _ => hBndnn q, ?_⟩
    intro t ht D hD hBD i x hx
    exact (hBnd ⟨⟨t, ht⟩, ⟨D, hD⟩, i⟩ hBD x hx).trans
      (Finset.single_le_sum (fun q _ => hBndnn q) (Finset.mem_univ _))
  obtain ⟨M, hMnn, hM⟩ := hMbound
  obtain ⟨Mf, hMf⟩ := IsCompact.exists_bound_of_continuousOn hA
    (f := fun z : EuclideanSpace ℝ (Fin (n + 1)) => (u (WithLp.ofLp z)) 0) (by exact ((continuous_apply 0).comp ((LinearMap.continuous_of_finiteDimensional u.toLinearMap).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℝ)))).continuousOn)
  set C0 := M + |Mf| + 1 with hC0def
  have hC0nn : 0 ≤ C0 := by
    rw [hC0def]
    linarith [hMnn, abs_nonneg Mf]
  have hC0M : M ≤ C0 := by
    rw [hC0def]
    linarith [abs_nonneg Mf]
  have hC0f : Mf ≤ C0 := by
    rw [hC0def]
    linarith [hMnn, le_abs_self Mf]
  -- The family of affine sections: interpolants of extended heights, plus two constants.
  set Sfam : Set (Finset (EuclideanSpace ℝ (Fin N0)) ×
      (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)) :=
    {p | (p.1 ∈ L0.faces ∧ ∃ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
        (p.1 : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))) ∧
          p = (p.1, aff t ht D hD hBD i)) ∨
      (p.1 ∈ L0.faces ∧ (p.2 = ContinuousAffineMap.const ℝ _ C0 ∨
        p.2 = ContinuousAffineMap.const ℝ _ (-C0)))} with hSfamdef
  have hS1 : ∀ p ∈ Sfam, p.1 ∈ L0.faces := by
    intro p hp
    rw [hSfamdef] at hp
    rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
  have hSface : ∀ p ∈ Sfam, ∀ s ⊆ p.1, s.Nonempty → (s, p.2) ∈ Sfam := by
    intro p hp s hsub hne
    have hsface : s ∈ L0.faces := (L0.isRelLowerSet_faces (hS1 p hp)).2 hsub hne
    rw [hSfamdef] at hp ⊢
    rcases hp with ⟨-, t, ht, D, hD, hBD, i, hpt, hpc⟩ | ⟨-, hpc⟩
    · have hp2 : p.2 = aff t ht D hD hBD i := congrArg Prod.snd hpc
      refine Or.inl ⟨hsface, t, ht, D, hD, hBD, i, ?_,
        Prod.ext_iff.mpr ⟨rfl, hp2⟩⟩
      exact (Finset.coe_subset.mpr hsub).trans hpt
    · exact Or.inr ⟨hsface, hpc⟩
  -- Values of a section over a face are the values of the corresponding extended height.
  have hSval : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0)))
      {c : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ} (hc : (s, c) ∈ Sfam),
      (∃ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
        (hBDs : cellOf s (hS1 (s, c) hc) ⊆ closure D) (i : Fin (k D)),
        ∀ v ∈ s, c v = Ffun s (hS1 (s, c) hc) D hD hBDs i v) ∨
      c = ContinuousAffineMap.const ℝ _ C0 ∨ c = ContinuousAffineMap.const ℝ _ (-C0) := by
    intro s c hc
    have hsface : s ∈ L0.faces := hS1 (s, c) hc
    rw [hSfamdef] at hc
    rcases hc with ⟨-, t, ht, D, hD, hBD, i, hsubt, hpc⟩ | ⟨-, hconst⟩
    · have hceq : c = aff t ht D hD hBD i := congrArg Prod.snd hpc
      have hBDs : cellOf s hsface ⊆ closure D :=
        hcellTrans t ht s hsface hsubt D hD hBD
      refine Or.inl ⟨D, hD, hBDs, i, fun v hv => ?_⟩
      have step1 : c v = Ffun t ht D hD hBD i v := by
        rw [hceq]
        exact haff t ht D hD hBD i (hsubt (Finset.mem_coe.mpr hv))
      exact step1.trans (hFrestrict t ht s hsface hsubt D hD hBD hBDs i
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))
    · rcases hconst with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hStotal : TauCeti.IsTotalOnVertices Sfam := by
    refine isTotalOnVertices_of_forall fun s a b ha hb => ?_
    have hsface : s ∈ L0.faces := hS1 (s, a) ha
    have hbound : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
        (hBDs : cellOf s (hS1 (s, a) ha) ⊆ closure D) (i : Fin (k D))
        (v : EuclideanSpace ℝ (Fin N0)) (hv : v ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))),
        |Ffun s (hS1 (s, a) ha) D hD hBDs i v| ≤ C0 :=
      fun D hD hBDs i v hv => (hM s _ D hD hBDs i v hv).trans hC0M
    rcases hSval s ha with (⟨D1, hD1, hBD1, i1, ha1⟩ | rfl | rfl)
    · rcases hSval s hb with (⟨D2, hD2, hBD2, i2, hb2⟩ | rfl | rfl)
      · rcases le_total (σfun D1 hD1 (cellOf s (hS1 (s, a) ha)) (hcellOf_spec s _).1 hBD1 i1)
            (σfun D2 hD2 (cellOf s (hS1 (s, a) ha)) (hcellOf_spec s _).1 hBD2 i2) with hle | hle
        · refine Or.inl fun v hv => ?_
          rw [ha1 v hv, hb2 v hv]
          refine hLeInt s (hS1 (s, a) ha) (hFcont s _ D1 hD1 hBD1 i1)
            (hFcont s _ D2 hD2 hBD2 i2) ?_ v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
          intro x hxint
          have hxspace : x ∈ K0.space := by
            have hmem := L0.convexHull_subset_space (hS1 (s, a) ha)
              (intrinsicInterior_subset hxint)
            rwa [hL0space] at hmem
          exact (hFint s (hS1 (s, a) ha) D1 hD1 hBD1 i1 ⟨x, hxspace⟩ hxint).trans_le
            ((((hstack.stack (cellOf s (hS1 (s, a) ha)) (hcellOf_spec s _).1).strictMono
              ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec s _).2 ⟨x, hxspace⟩ hxint⟩).monotone hle).trans
              (hFint s (hS1 (s, a) ha) D2 hD2 hBD2 i2 ⟨x, hxspace⟩ hxint).symm.le)
        · refine Or.inr fun v hv => ?_
          rw [ha1 v hv, hb2 v hv]
          refine hLeInt s (hS1 (s, a) ha) (hFcont s _ D2 hD2 hBD2 i2)
            (hFcont s _ D1 hD1 hBD1 i1) ?_ v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
          intro x hxint
          have hxspace : x ∈ K0.space := by
            have hmem := L0.convexHull_subset_space (hS1 (s, a) ha)
              (intrinsicInterior_subset hxint)
            rwa [hL0space] at hmem
          exact (hFint s (hS1 (s, a) ha) D2 hD2 hBD2 i2 ⟨x, hxspace⟩ hxint).trans_le
            ((((hstack.stack (cellOf s (hS1 (s, a) ha)) (hcellOf_spec s _).1).strictMono
              ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec s _).2 ⟨x, hxspace⟩ hxint⟩).monotone hle).trans
              (hFint s (hS1 (s, a) ha) D1 hD1 hBD1 i1 ⟨x, hxspace⟩ hxint).symm.le)
      · refine Or.inl fun v hv => ?_
        rw [ha1 v hv]
        exact (abs_le.mp (hbound D1 hD1 hBD1 i1 v
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).2
      · refine Or.inr fun v hv => ?_
        rw [ha1 v hv]
        exact (abs_le.mp (hbound D1 hD1 hBD1 i1 v
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).1
    · rcases hSval s hb with (⟨D2, hD2, hBD2, i2, hb2⟩ | rfl | rfl)
      · refine Or.inr fun v hv => ?_
        rw [hb2 v hv]
        exact (abs_le.mp (hbound D2 hD2 hBD2 i2 v
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).2
      · exact Or.inl fun v _ => le_rfl
      · exact Or.inr fun v _ => by show (-C0 : ℝ) ≤ C0; linarith [hC0nn]
    · rcases hSval s hb with (⟨D2, hD2, hBD2, i2, hb2⟩ | rfl | rfl)
      · refine Or.inl fun v hv => ?_
        rw [hb2 v hv]
        exact (abs_le.mp (hbound D2 hD2 hBD2 i2 v
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).1
      · exact Or.inl fun v _ => by show (-C0 : ℝ) ≤ C0; linarith [hC0nn]
      · exact Or.inl fun v _ => le_rfl
  -- The affine interpolant over a face agrees with the parent interpolant there.
  have haffEqOn : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hsub : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D)
      (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff t ht D hD hBD i)) (⇑(aff s hs D hD hBDs i))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := by
    intro s hs t ht hsub D hD hBD hBDs i x hx
    have hEqs : Set.EqOn (⇑(aff t ht D hD hBD i)) (⇑(aff s hs D hD hBDs i))
        (s : Set (EuclideanSpace ℝ (Fin N0))) := by
      intro v hv
      rw [haff t ht D hD hBD i (hsub hv),
        hFrestrict t ht s hs hsub D hD hBD hBDs i (subset_convexHull ℝ _ hv),
        haff s hs D hD hBDs i hv]
    have hEqs' : Set.EqOn (aff t ht D hD hBD i).toAffineMap
        (aff s hs D hD hBDs i).toAffineMap (s : Set (EuclideanSpace ℝ (Fin N0))) := hEqs
    exact AffineMap.eqOn_affineSpan hEqs' (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex hx)
  -- The section family is finite.
  have hSfine : Sfam.Finite := by
    set Aset : Set (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ) :=
      (Set.range fun q : Σ t : ↥L0.faces, Σ D : ↥𝒟, Fin (k D.val) =>
        if h : cellOf q.1.1 q.1.2 ⊆ closure q.2.1.1
        then aff q.1.1 q.1.2 q.2.1.1 q.2.1.2 h q.2.2
        else ContinuousAffineMap.const ℝ _ 0) ∪
      {ContinuousAffineMap.const ℝ _ C0, ContinuousAffineMap.const ℝ _ (-C0)} with hAsetdef
    have hAfin : Aset.Finite :=
      (Set.finite_range _).union (Set.Finite.insert _ (Set.finite_singleton _))
    refine Set.Finite.subset (hL0fin.prod hAfin) ?_
    intro p hp
    refine ⟨hS1 p hp, ?_⟩
    rw [hSfamdef] at hp
    rcases hp with ⟨-, t, ht, D, hD, hBD, i, -, hpc⟩ | ⟨-, hconst⟩
    · refine Or.inl ⟨⟨⟨t, ht⟩, ⟨D, hD⟩, i⟩, ?_⟩
      show (if h : cellOf t ht ⊆ closure D then aff t ht D hD h i
        else ContinuousAffineMap.const ℝ _ 0) = p.2
      rw [dif_pos hBD]
      exact (congrArg Prod.snd hpc).symm
    · rcases hconst with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hgraphfin : (TauCeti.rectilinearGraphs Sfam).Finite := by
    refine Set.Finite.subset (hSfine.image (fun p : Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ) => (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))).graphOn (⇑p.2))) ?_
    intro C hC
    obtain ⟨p, hpS, hEq⟩ := TauCeti.mem_rectilinearGraphs.mp hC
    exact ⟨p, hpS, hEq⟩
  haveI : Fintype ↥(TauCeti.rectilinearGraphs Sfam) := hgraphfin.fintype
  have hSlf : LocallyFinite fun C : ↥(TauCeti.rectilinearGraphs Sfam) =>
      (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) :=
    locallyFinite_of_finite _
  obtain ⟨L, hLspace, hLrestrict, hLfaces, hLlf⟩ :=
    TauCeti.exists_subdivision_rectilinearCells hlfL0 hS1 hSface hStotal hSlf
  have hC0pos : 1 ≤ C0 := by
    rw [hC0def]
    linarith [hMnn, abs_nonneg Mf]
  have hC0gt : M < C0 := by
    rw [hC0def]
    linarith [abs_nonneg Mf]
  -- The carrier of a point of an open simplex lies below every face whose hull contains it.
  have hcarrier : ∀ {τ s : Finset (EuclideanSpace ℝ (Fin N0))} {x : EuclideanSpace ℝ (Fin N0)},
      τ ∈ L0.faces → s ∈ L0.faces →
      x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → τ ⊆ s := by
    intro τ s x hτ hs hxτ hxs
    obtain ⟨τ', hτ', hτ's, hxτ'⟩ := Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hs hxs
    have hEq : τ = τ' := Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hτ hτ' hxτ hxτ'
    rw [hEq]
    exact hτ's
  -- Each open simplex of the original complex also lies over a unique cell.
  have hcellOfK0 : ∀ s ∈ K0.faces, ∃! B ∈ 𝒟, ∀ x : K0.space,
      x.val ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) →
        bpS x ∈ B := by
    intro s hs
    have hsne : (s : Set (EuclideanSpace ℝ (Fin N0))).Nonempty := by
      obtain ⟨v, hv⟩ := K0.nonempty_of_mem_faces hs
      exact ⟨v, hv⟩
    have hhullne : (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))).Nonempty := by
      obtain ⟨v, hv⟩ := hsne
      exact ⟨v, subset_convexHull ℝ _ hv⟩
    obtain ⟨x0, hx0int⟩ :=
      Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hhullne
    have hx0hull : x0 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) :=
      intrinsicInterior_subset hx0int
    have hx0space : x0 ∈ K0.space := K0.convexHull_subset_space hs hx0hull
    set x0S : K0.space := ⟨x0, hx0space⟩ with hx0S_def
    obtain ⟨B0, ⟨hB0D, hx0B0⟩, -⟩ := hstack.base_cad.isPartition.2 (bpS x0S)
    refine ⟨B0, ⟨hB0D, ?_⟩, ?_⟩
    · have hads := hadapt0 (WithLp.toLp 2 '' B0) (Set.mem_image_of_mem _ hB0D) s hs
      have hsub : (fun x : K0.space => (e0 x).val) ''
          {x | x.val ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))))}
          ⊆ WithLp.toLp 2 '' B0 := by
        rcases hads with hsub | hdisj
        · exact hsub
        · exfalso
          have hmem1 : (e0 x0S).val ∈ (fun x : K0.space => (e0 x).val) ''
              {x | x.val ∈ intrinsicInterior ℝ
                (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))))} :=
            ⟨x0S, hx0int, rfl⟩
          have hmem2 : (e0 x0S).val ∈ WithLp.toLp 2 '' B0 :=
            ⟨bpS x0S, hx0B0, WithLp.toLp_ofLp 2 _⟩
          exact (Set.disjoint_left.mp hdisj hmem1) hmem2
      intro x hxint
      have hxval : (e0 x).val ∈ WithLp.toLp 2 '' B0 := hsub ⟨x, hxint, rfl⟩
      obtain ⟨b, hb, hb2⟩ := hxval
      have hbx : bpS x = b := by
        show WithLp.ofLp (e0 x).val = b
        rw [← hb2]
      rw [hbx]
      exact hb
    · intro B hB
      exact (hstack.base_cad.isPartition.2 (bpS x0S)).unique
        ⟨hB.1, hB.2 x0S hx0int⟩ ⟨hB0D, hx0B0⟩
  -- Every face has a vertex lying over its own cell (the centroid vertex).
  have hcentVertex : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      ∃ v ∈ τ, ∃ hv : v ∈ K0.space, bpS ⟨v, hv⟩ ∈ cellOf τ hτ := by
    intro τ hτ
    obtain ⟨s0, hs0, hcent, hint⟩ := hL0cent τ hτ
    haveI : Nonempty ↥s0 := (K0.nonempty_of_mem_faces hs0).coe_sort
    have hcentint : s0.centroid ℝ id ∈ intrinsicInterior ℝ
        (convexHull ℝ (s0 : Set (EuclideanSpace ℝ (Fin N0)))) := by
      have h := (K0.indep hs0).centroid_mem_intrinsicInterior_convexHull
      rwa [Finset.centroid_univ, Subtype.range_coe_subtype] at h
    have hspace : s0.centroid ℝ id ∈ K0.space :=
      K0.convexHull_subset_space hs0 (intrinsicInterior_subset hcentint)
    refine ⟨s0.centroid ℝ id, hcent, hspace, ?_⟩
    have hne : (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))).Nonempty := by
      obtain ⟨v, hv⟩ := L0.nonempty_of_mem_faces hτ
      exact ⟨v, subset_convexHull ℝ _ hv⟩
    obtain ⟨x0, hx0int⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hne
    have hx0space : x0 ∈ K0.space := by
      have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hx0int)
      rwa [hL0space] at hmem
    obtain ⟨B0, ⟨hB0D, hB0prop⟩, -⟩ := hcellOfK0 s0 hs0
    have hcellEq : B0 = cellOf τ hτ :=
      (hstack.base_cad.isPartition.2 (bpS ⟨x0, hx0space⟩)).unique
        ⟨hB0D, hB0prop ⟨x0, hx0space⟩ (hint hx0int)⟩
        ⟨(hcellOf_spec τ hτ).1, (hcellOf_spec τ hτ).2 ⟨x0, hx0space⟩ hx0int⟩
    rw [← hcellEq]
    exact hB0prop ⟨s0.centroid ℝ id, hspace⟩ hcentint
  -- Affine inequalities and bounds on vertices extend to the hull.
  have haffleHull : ∀ {f g : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ}
      {s : Finset (EuclideanSpace ℝ (Fin N0))} (h : ∀ v ∈ s, f v ≤ g v)
      {x : EuclideanSpace ℝ (Fin N0)},
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → f x ≤ g x := by
    intro f g s h x hx
    have hconv : Convex ℝ ((g.toAffineMap - f.toAffineMap) ⁻¹' Set.Ici 0) :=
      (convex_Ici (0 : ℝ)).affine_preimage _
    have hsub : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆
        (g.toAffineMap - f.toAffineMap) ⁻¹' Set.Ici (0 : ℝ) := by
      intro v hv
      exact sub_nonneg.mpr (h v (Finset.mem_coe.mp hv))
    have hx2 : (0 : ℝ) ≤ g x - f x := convexHull_min hsub hconv hx
    linarith
  have haffAbsHull : ∀ {f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ}
      {s : Finset (EuclideanSpace ℝ (Fin N0))} (h : ∀ v ∈ s, |f v| ≤ M)
      {x : EuclideanSpace ℝ (Fin N0)},
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → |f x| ≤ M := by
    intro f s h x hx
    have hconv : Convex ℝ (f.toAffineMap ⁻¹' Set.Icc (-M) M) :=
      (convex_Icc (-M) M).affine_preimage _
    have hsub : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ f.toAffineMap ⁻¹' Set.Icc (-M) M := by
      intro v hv
      exact abs_le.mp (h v (Finset.mem_coe.mp hv))
    exact abs_le.mpr (convexHull_min hsub hconv hx)
  -- Extended heights over a face, evaluated over a subface, via the tower.
  have hFvalτ : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space) (hyhull : y.val ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))
      (hyB : bpS y ∈ cellOf τ hτ),
      Ffun s hs D hD hBDs i y.val = θ (cellOf τ hτ)
        (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) ⟨bpS y, hyB⟩ := by
    intro s hs τ hτ hτs D hD hBDs i y hyhull hyB
    exact (hFval s hs D hD hBDs i y (cellOf τ hτ) (hcellOf_spec τ hτ).1
        (hcellMono s hs τ hτ (Finset.coe_subset.mpr hτs)) hyB
        (convexHull_mono (Finset.coe_subset.mpr hτs) hyhull)).trans
      (htower D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs (cellOf τ hτ)
        (hcellOf_spec τ hτ).1 (hcellMono s hs τ hτ (Finset.coe_subset.mpr hτs))
        (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i ⟨bpS y, hyB⟩).symm
  -- The comap filter at a closure point is nontrivial.
  have hcomapNeBot : ∀ (C : Set (Fin n → ℝ)) (x : Fin n → ℝ), x ∈ closure C →
      NeBot (comap (Subtype.val : C → (Fin n → ℝ)) (𝓝 x)) := by
    intro C x hx
    rw [Filter.neBot_iff]
    intro hbot
    have hmem : (∅ : Set C) ∈ comap (Subtype.val : C → (Fin n → ℝ)) (𝓝 x) := by
      rw [hbot]
      exact Filter.mem_bot
    obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hmem
    obtain ⟨y, hyV, hyC⟩ := mem_closure_iff.mp hx (interior V) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hV)
    have hyV2 : y ∈ V := interior_subset hyV
    exact hVU (show (⟨y, hyC⟩ : C) ∈ Subtype.val ⁻¹' V from hyV2)
  -- Index surjections are monotone at any point of the target cell.
  have hσmonoPt : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (i j : Fin (k C)), i ≤ j →
      σfun C hC B hB hsub i ≤ σfun C hC B hB hsub j := by
    intro C hC B hB hsub x i j hij
    haveI : NeBot (comap Subtype.val (𝓝 x.val)) :=
      hcomapNeBot C x.val (hsub x.property)
    have hle : θ B (σfun C hC B hB hsub i) x ≤ θ B (σfun C hC B hB hsub j) x :=
      le_of_tendsto_of_tendsto (hσlim C hC B hB hsub i x) (hσlim C hC B hB hsub j x)
        (Filter.Eventually.of_forall fun y => ((hstack.stack C hC).strictMono y).monotone hij)
    exact ((hstack.stack B hB).strictMono x).le_iff_le.mp hle
  -- The self-surjection is the identity on indices.
  have hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j := by
    intro B hB j x
    haveI : NeBot (comap Subtype.val (𝓝 x.val)) :=
      hcomapNeBot B x.val (subset_closure x.property)
    have hEq : θ B (σfun B hB B hB subset_closure j) x = θ B j x :=
      tendsto_nhds_unique (hσlim B hB B hB subset_closure j x)
        (((hstack.stack B hB).continuous j).tendsto x |>.mono_left
          (IsInducing.subtypeVal.nhds_eq_comap x).ge)
    exact ((hstack.stack B hB).strictMono x).injective hEq
  -- Tower coherence for indices, at a point of the smallest cell.
  have hσcoh : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (Bs : Set (Fin n → ℝ)) (hBs : Bs ∈ 𝒟)
      (hsubD : Bs ⊆ closure D) (Bτ : Set (Fin n → ℝ)) (hBτ : Bτ ∈ 𝒟)
      (hsubBs : Bτ ⊆ closure Bs) (hsubDτ : Bτ ⊆ closure D) (i : Fin (k D)) (x : Bτ),
      σfun D hD Bτ hBτ hsubDτ i = σfun Bs hBs Bτ hBτ hsubBs (σfun D hD Bs hBs hsubD i) := by
    intro D hD Bs hBs hsubD Bτ hBτ hsubBs hsubDτ i x
    exact ((hstack.stack Bτ hBτ).strictMono x).injective
      (htower D hD Bs hBs hsubD Bτ hBτ hsubBs hsubDτ i x)
  -- Surjective monotone index maps move by at most one step.
  have hσsucc : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (j : Fin (k C)) (hj : j.val + 1 < k C),
      (σfun C hC B hB hsub ⟨j.val + 1, hj⟩).val ≤ (σfun C hC B hB hsub j).val + 1 := by
    intro C hC B hB hsub x j hj
    by_contra hgt
    push_neg at hgt
    have hlt : (σfun C hC B hB hsub j).val + 1 < k B :=
      lt_trans hgt (σfun C hC B hB hsub ⟨j.val + 1, hj⟩).isLt
    obtain ⟨j', hj'⟩ := hσsurj C hC B hB hsub ⟨(σfun C hC B hB hsub j).val + 1, hlt⟩
    have hval : (σfun C hC B hB hsub j').val = (σfun C hC B hB hsub j).val + 1 := by
      have h2 := congrArg Fin.val hj'
      simpa using h2
    rcases le_total j' j with hle | hle
    · have hle2 : (σfun C hC B hB hsub j').val ≤ (σfun C hC B hB hsub j).val :=
        hσmonoPt C hC B hB hsub x j' j hle
      omega
    · have hne : j ≠ j' := by
        intro he
        rw [he] at hval
        omega
      have hlt2 : (⟨j.val + 1, hj⟩ : Fin (k C)) ≤ j' := by
        have h1 : j.val ≤ j'.val := hle
        have h2 : j.val ≠ j'.val := fun he => hne (Fin.eq_of_val_eq he)
        show j.val + 1 ≤ j'.val
        omega
      have hle3 : (σfun C hC B hB hsub ⟨j.val + 1, hj⟩).val ≤
          (σfun C hC B hB hsub j').val :=
        hσmonoPt C hC B hB hsub x ⟨j.val + 1, hj⟩ j' hlt2
      omega
  -- Extended heights normalize to heights over the face's own cell.
  have hFnorm : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (Ffun s hs D hD hBDs i)
        (Ffun s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure
          (σfun D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs i))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := by
    intro s hs D hD hBDs i
    refine hEqOnInt s hs (hFcont s hs D hD hBDs i) (hFcont s hs _ _ _ _) ?_
    intro x hx
    have hxspace : x ∈ K0.space := by
      have hmem := L0.convexHull_subset_space hs (intrinsicInterior_subset hx)
      rwa [hL0space] at hmem
    exact (hFint s hs D hD hBDs i ⟨x, hxspace⟩ hx).trans
      ((htower D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs (cellOf s hs)
          (hcellOf_spec s hs).1 subset_closure hBDs i
          ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec s hs).2 ⟨x, hxspace⟩ hx⟩).trans
        (hFint s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure
          (σfun D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs i) ⟨x, hxspace⟩ hx).symm)
  have haffNorm : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff s hs D hD hBDs i))
        (⇑(aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure
          (σfun D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs i)))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := by
    intro s hs D hD hBDs i x hx
    have hEqs : Set.EqOn (aff s hs D hD hBDs i).toAffineMap
        (aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure
          (σfun D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs i)).toAffineMap
        (s : Set (EuclideanSpace ℝ (Fin N0))) := by
      intro v hv
      exact (haff s hs D hD hBDs i hv).trans
        ((hFnorm s hs D hD hBDs i (subset_convexHull ℝ _ hv)).trans
          (haff s hs _ _ _ _ hv).symm)
    exact AffineMap.eqOn_affineSpan hEqs
      (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex hx)
  -- Canonical affine heights over a face are monotone in the section index.
  have haffMonoτ : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j1 j2 : Fin (k (cellOf τ hτ))), j1 ≤ j2 →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 x ≤
          aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 x := by
    intro τ hτ j1 j2 hj x hx
    refine haffleHull (fun v hv => ?_) hx
    have hvspace : v ∈ K0.space := by
      have hmem := L0.convexHull_subset_space hτ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
      rwa [hL0space] at hmem
    have hselv : ({v} : Finset (EuclideanSpace ℝ (Fin N0))) ∈ L0.faces :=
      (L0.isRelLowerSet_faces hτ).2 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    have hvin : v ∈ intrinsicInterior ℝ
        (convexHull ℝ (({v} : Finset (EuclideanSpace ℝ (Fin N0))) : Set (EuclideanSpace ℝ (Fin N0)))) := by
      rw [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton]
      exact Set.mem_singleton v
    have hvB : bpS ⟨v, hvspace⟩ ∈ cellOf {v} hselv :=
      (hcellOf_spec {v} hselv).2 ⟨v, hvspace⟩ hvin
    refine (haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv)).trans_le ?_
    refine (hFvalτ τ hτ {v} hselv (Finset.singleton_subset_iff.mpr hv) (cellOf τ hτ)
      (hcellOf_spec τ hτ).1 subset_closure j1 ⟨v, hvspace⟩
      (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).trans_le ?_
    have hmono : θ (cellOf {v} hselv)
        (σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf {v} hselv)
          (hcellOf_spec {v} hselv).1
          (hcellMono τ hτ {v} hselv (Finset.singleton_subset_iff.mpr hv)) j1)
        ⟨bpS ⟨v, hvspace⟩, hvB⟩ ≤
      θ (cellOf {v} hselv)
        (σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf {v} hselv)
          (hcellOf_spec {v} hselv).1
          (hcellMono τ hτ {v} hselv (Finset.singleton_subset_iff.mpr hv)) j2)
        ⟨bpS ⟨v, hvspace⟩, hvB⟩ :=
      ((hstack.stack (cellOf {v} hselv) (hcellOf_spec {v} hselv).1).strictMono
        ⟨bpS ⟨v, hvspace⟩, hvB⟩).monotone
        (hσmonoPt (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf {v} hselv)
          (hcellOf_spec {v} hselv).1
          (hcellMono τ hτ {v} hselv (Finset.singleton_subset_iff.mpr hv))
          ⟨bpS ⟨v, hvspace⟩, hvB⟩ j1 j2 hj)
    refine hmono.trans ?_
    refine (hFvalτ τ hτ {v} hselv (Finset.singleton_subset_iff.mpr hv) (cellOf τ hτ)
      (hcellOf_spec τ hτ).1 subset_closure j2 ⟨v, hvspace⟩
      (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).symm.le.trans ?_
    exact (haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv)).symm.le
  -- Canonical heights over a face are strictly monotone at interior points.
  have haffStrictτ : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j1 j2 : Fin (k (cellOf τ hτ))), j1 < j2 →
      ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))),
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 x <
          aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 x := by
    intro τ hτ j1 j2 hj x hx
    have hx' : x ∈ intrinsicInterior ℝ
        (convexHull ℝ (Set.range ((↑) : ↥τ → EuclideanSpace ℝ (Fin N0)))) := by
      rwa [Subtype.range_coe_subtype]
    obtain ⟨w, hwpos, hwsum, hwx⟩ :=
      (L0.indep hτ).mem_intrinsicInterior_convexHull_iff.mp hx'
    have hsum : ∀ j : Fin (k (cellOf τ hτ)),
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j x =
          ∑ i : ↥τ, w i • aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1
            subset_closure j i.val := by
      intro j
      have h2 := Finset.map_affineCombination Finset.univ ((↑) : ↥τ → EuclideanSpace ℝ (Fin N0)) w hwsum
        (aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j).toAffineMap
      rw [hwx, Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h2
      exact h2
    rw [hsum j1, hsum j2]
    obtain ⟨v0, hv0τ, hv0space, hv0B⟩ := hcentVertex τ hτ
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨v0, hv0τ⟩, Finset.mem_univ _, ?_⟩
    · exact smul_le_smul_of_nonneg_left
        (haffMonoτ τ hτ j1 j2 hj.le i.val (subset_convexHull ℝ _ i.property)) (hwpos i).le
    · refine smul_lt_smul_of_pos_left ?_ (hwpos ⟨v0, hv0τ⟩)
      have e1 : aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 v0 =
          θ (cellOf τ hτ) j1 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
        (haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv0τ)).trans
          ((hFvalτ τ hτ τ hτ (Finset.Subset.refl τ) (cellOf τ hτ) (hcellOf_spec τ hτ).1
              subset_closure j1 ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0τ) hv0B).trans
            (congrArg (fun j => θ (cellOf τ hτ) j ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)
              (hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1 j1 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)))
      have e2 : aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 v0 =
          θ (cellOf τ hτ) j2 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
        (haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv0τ)).trans
          ((hFvalτ τ hτ τ hτ (Finset.Subset.refl τ) (cellOf τ hτ) (hcellOf_spec τ hτ).1
              subset_closure j2 ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0τ) hv0B).trans
            (congrArg (fun j => θ (cellOf τ hτ) j ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)
              (hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1 j2 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)))
      rw [e1, e2]
      exact ((hstack.stack (cellOf τ hτ) (hcellOf_spec τ hτ).1).strictMono
        ⟨bpS ⟨v0, hv0space⟩, hv0B⟩).lt_iff_lt.mpr hj
  -- Data of each rectilinear cell: base face, true heights, affine sections, collapse.
  have hcelldata := stackLiftCellData hL0space hstack hcellOf_spec hFcont hFint hFval
    haff hEqOnInt hLeInt hcellMono hcellTrans haffEqOn haffAbsHull haffleHull hFvalτ
    hcarrier hσmonoPt hσself hσcoh hcentVertex hM hC0nn hC0M hC0pos hC0gt hSfamdef hS1
  choose sC hsC F1C F2C aC bC hCeqC hF1contC hF2contC hFleC haffleC hcollapseC hrep1C hrep2C
    hidxC using hcelldata
  -- Extended canonical heights and affine sections over a face, with constant ends.
  set Fext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      Fin (k (cellOf τ hτ) + 2) → EuclideanSpace ℝ (Fin N0) → ℝ := fun τ hτ i =>
    if h : i.val = 0 then (fun _ => -C0)
    else if h2 : i.val = k (cellOf τ hτ) + 1 then (fun _ => C0)
    else Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
      (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) with hFextdef
  set Aext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      Fin (k (cellOf τ hτ) + 2) → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ) := fun τ hτ i =>
    if h : i.val = 0 then ContinuousAffineMap.const ℝ _ (-C0)
    else if h2 : i.val = k (cellOf τ hτ) + 1 then ContinuousAffineMap.const ℝ _ C0
    else aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
      (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) with hAextdef
  have hFext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = -C0 := by
    intro τ hτ i hi x
    simp only [hFextdef, dif_pos hi]
  have hFextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)), Fext τ hτ i x = C0 := by
    intro τ hτ i hi x
    have hi0 : i.val ≠ 0 := by
      rw [hi]
      omega
    simp only [hFextdef, dif_neg hi0, dif_pos hi]
  have hFextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0) (hi2 : i.val ≠ k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x := by
    intro τ hτ i hi hi2 x
    simp only [hFextdef, dif_neg hi, dif_neg hi2]
  have hAext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ i x = -C0 := by
    intro τ hτ i hi x
    simp only [hAextdef, dif_pos hi]
    rfl
  have hAextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)), Aext τ hτ i x = C0 := by
    intro τ hτ i hi x
    have hi0 : i.val ≠ 0 := by
      rw [hi]
      omega
    simp only [hAextdef, dif_neg hi0, dif_pos hi]
    rfl
  have hAextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0) (hi2 : i.val ≠ k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ i x = aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x := by
    intro τ hτ i hi hi2 x
    simp only [hAextdef, dif_neg hi, dif_neg hi2]
  -- Canonical extended heights are monotone over a face.
  obtain ⟨hFmonoτ, hAextStrict, hFextStrict⟩ := stackLiftFmono hstack hL0space hcellOf_spec
    hFcont hFint haff hLeInt hM hC0pos hC0gt haffAbsHull haffStrictτ hσself hFext0
    hFextTop hFextMid hAext0 hAextTop hAextMid
  have hbracket : ∀ (m : ℕ) (V : Fin (m + 2) → ℝ),
      (∀ i j : Fin (m + 2), i < j → V i < V j) →
      V ⟨0, by omega⟩ = -C0 → V ⟨m + 1, by omega⟩ = C0 →
      ∀ t ∈ Set.Icc (-C0) C0, ∃ l : Fin (m + 1),
        V ⟨l.val, by have h1 := l.isLt; omega⟩ ≤ t ∧
          t ≤ V ⟨l.val + 1, by have h1 := l.isLt; omega⟩ := by
    intro m V _hstrict h0 htop t ht
    have eb0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ :=
      Fin.eq_of_val_eq (Fin.val_zero _)
    have eblast : Fin.last (m + 1) = ⟨m + 1, by omega⟩ :=
      Fin.eq_of_val_eq (Fin.val_last _)
    have ht' : t ∈ Set.Icc (V 0) (V (Fin.last (m + 1))) := by
      rw [eb0, eblast, h0, htop]
      exact ht
    obtain ⟨l, hl⟩ := TauCeti.exists_mem_Icc_castSucc_succ V (Nat.succ_ne_zero m) ht'
    refine ⟨l, ?_, ?_⟩
    · have ec1 : (⟨l.val, by have h1 := l.isLt; omega⟩ : Fin (m + 2)) = l.castSucc :=
        Fin.eq_of_val_eq (Fin.val_castSucc l).symm
      rw [ec1]
      exact hl.1
    · have es1 : (⟨l.val + 1, by have h1 := l.isLt; omega⟩ : Fin (m + 2)) = l.succ :=
        Fin.eq_of_val_eq (Fin.val_succ l).symm
      rw [es1]
      exact hl.2
  -- Collapse for canonical consecutive pairs over a face.
  have hcollapseCanon := stackLiftCollapseCanon hL0space hstack hcellOf_spec haff hFcont hM hC0gt
    hEqOnInt haffAbsHull haffEqOn haffNorm haffStrictτ hcarrier hcellMono hcellTrans
    hσmonoPt hFvalτ hFext0 hFextTop hFextMid hAext0 hAextTop hAextMid
  have hPLnum := stackLiftPLNum
  -- Generic PL uniqueness for two strictly monotone families over a face.
  have hPLuniqGen : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (x : EuclideanSpace ℝ (Fin N0))
      (F G : Fin (k (cellOf τ hτ) + 2) →
        EuclideanSpace ℝ (Fin N0) → ℝ)
      (hGstrict : ∀ i j : Fin (k (cellOf τ hτ) + 2), i < j → G i x < G j x)
      (t : ℝ) (l1 l2 l3 l4 : Fin (k (cellOf τ hτ) + 2))
      (hl12 : l1.val ≤ l2.val ∧ l2.val ≤ l1.val + 1)
      (hl34 : l3.val ≤ l4.val ∧ l4.val ≤ l3.val + 1)
      (ht1 : t ∈ Set.Icc (G l1 x) (G l2 x))
      (ht2 : t ∈ Set.Icc (G l3 x) (G l4 x)),
      vertInterp (F l1) (F l2) (G l1) (G l2) (x, t) =
        vertInterp (F l3) (F l4) (G l3) (G l4) (x, t) := by
    intro τ hτ x F G hGstrict t l1 l2 l3 l4 hl12 hl34 ht1 ht2
    have hGinj : ∀ i j : Fin (k (cellOf τ hτ) + 2), G i x = G j x → i = j := by
      intro i j hEq
      rcases lt_trichotomy i j with h | h | h
      · have hlt := hGstrict i j h
        linarith [hEq, hlt]
      · exact h
      · have hlt := hGstrict j i h
        linarith [hEq, hlt]
    have hcase : ∀ (a b c d : Fin (k (cellOf τ hτ) + 2)),
        a.val ≤ b.val → b.val ≤ a.val + 1 → c.val ≤ d.val → d.val ≤ c.val + 1 →
        a.val ≤ c.val →
        t ∈ Set.Icc (G a x) (G b x) → t ∈ Set.Icc (G c x) (G d x) →
        vertInterp (F a) (F b) (G a) (G b) (x, t) =
          vertInterp (F c) (F d) (G c) (G d) (x, t) := by
      intro a b c d hab hbd hcd hdd hac ht1 ht2
      have hcb : c.val ≤ b.val := by
        by_contra hgt
        push_neg at hgt
        have hlt := hGstrict b c hgt
        linarith [ht1.2, ht2.1, hlt]
      have hdisj1 : G c x = G a x ∨ G c x = G b x := by
        have hv : c.val = a.val ∨ c.val = b.val := by
          by_cases hc_eq : c.val = a.val
          · exact Or.inl hc_eq
          · exact Or.inr (by omega)
        rcases hv with hv | hv
        · exact Or.inl (congrArg (fun i => G i x) (Fin.eq_of_val_eq hv))
        · exact Or.inr (congrArg (fun i => G i x) (Fin.eq_of_val_eq hv))
      have hdisj2 : G c x = G b x ∨ G d x = G c x ∨ G d x = G b x := by
        have hv : c.val = b.val ∨ d.val = c.val ∨ d.val = b.val := by omega
        rcases hv with hv | hv | hv
        · exact Or.inl (congrArg (fun i => G i x) (Fin.eq_of_val_eq hv))
        · exact Or.inr (Or.inl (congrArg (fun i => G i x) (Fin.eq_of_val_eq hv)))
        · exact Or.inr (Or.inr (congrArg (fun i => G i x) (Fin.eq_of_val_eq hv)))
      have hf13 : G a x = G c x → F a x = F c x :=
        fun h => congrFun (congrArg F (hGinj _ _ h)) x
      have hf23 : G b x = G c x → F b x = F c x :=
        fun h => congrFun (congrArg F (hGinj _ _ h)) x
      have hf24 : G b x = G d x → F b x = F d x :=
        fun h => congrFun (congrArg F (hGinj _ _ h)) x
      have hf12 : G a x = G b x → F a x = F b x :=
        fun h => congrFun (congrArg F (hGinj _ _ h)) x
      have hf34 : G c x = G d x → F c x = F d x :=
        fun h => congrFun (congrArg F (hGinj _ _ h)) x
      have hle13 : G a x ≤ G c x := by
        rcases lt_trichotomy a c with h | h | h
        · exact (hGstrict a c h).le
        · rw [h]
        · have h2 : c.val < a.val := h
          omega
      have hnum := hPLnum (G a x) (G b x) (G c x) (G d x)
        (F a x) (F b x) (F c x) (F d x) t
        hle13 (le_trans ht2.1 ht1.2) ht1 ht2 hdisj1 hdisj2 hf13 hf23 hf24 hf12 hf34
      rw [Prod.ext_iff]
      refine ⟨by rw [vertInterp_fst, vertInterp_fst], ?_⟩
      by_cases h1 : G a x = G b x <;> by_cases h2 : G c x = G d x
      · rw [vertInterp_snd_of_eq _ _ _ _ _ h1, vertInterp_snd_of_eq _ _ _ _ _ h2]
        rwa [if_pos h1, if_pos h2] at hnum
      · rw [vertInterp_snd_of_eq _ _ _ _ _ h1, vertInterp_snd_of_ne _ _ _ _ _ h2]
        rwa [if_pos h1, if_neg h2] at hnum
      · rw [vertInterp_snd_of_ne _ _ _ _ _ h1, vertInterp_snd_of_eq _ _ _ _ _ h2]
        rwa [if_neg h1, if_pos h2] at hnum
      · rw [vertInterp_snd_of_ne _ _ _ _ _ h1, vertInterp_snd_of_ne _ _ _ _ _ h2]
        rwa [if_neg h1, if_neg h2] at hnum
    rcases le_total l1.val l3.val with h | h
    · exact hcase l1 l2 l3 l4 hl12.1 hl12.2 hl34.1 hl34.2 h ht1 ht2
    · exact (hcase l3 l4 l1 l2 hl34.1 hl34.2 hl12.1 hl12.2 h ht2 ht1).symm
  -- The straightening map and its inverse, defined through carrier faces.
  obtain ⟨Φ, Ψ, hboundCell, hFcanon, haffCanon, hBpos, hσfirst, hσlastfirst, hFextBnd, hAextBnd,
    hFextMono, hAextMono, hΦformula, hΨformula, hΦfst, hΨfst, hΨΦ, hΦΨ⟩ :=
    stackLiftPhiPsi hstack hL0space bpS cellOf hcellOf_spec σfun hσsurj Ffun hFint hFval hFcont aff haff hM sC hsC F1C F2C aC bC hCeqC hF1contC hF2contC hFleC hrep1C hrep2C hidxC Fext Aext hEqOnInt hcellMono hcellTrans hC0nn hC0M haffEqOn hC0pos hC0gt hcentVertex haffleHull haffAbsHull hFvalτ hσself hσcoh haffNorm haffMonoτ hFext0 hFextTop hFextMid hAext0 hAextTop hAextMid hAextStrict hFextStrict hbracket hcollapseCanon hPLuniqGen hσmonoPt hFmonoτ hσsucc hS1 hSfamdef
  obtain ⟨hFextSucc, hAextSucc, hconstRep, hCanonCell⟩ :=
    stackLiftPhiPsi2 hstack hL0space bpS cellOf hcellOf_spec σfun hσsurj Ffun hFint hFval hFcont aff haff hM sC hsC F1C F2C aC bC hCeqC hF1contC hF2contC hFleC hrep1C hrep2C hidxC Fext Aext hEqOnInt hcellMono hcellTrans hC0nn hC0M haffEqOn hC0pos hC0gt hcentVertex haffleHull haffAbsHull hFvalτ hσself hσcoh haffNorm haffMonoτ hFext0 hFextTop hFextMid hAext0 hAextTop hAextMid hAextStrict hFextStrict hbracket hcollapseCanon hPLuniqGen hσmonoPt hFmonoτ hσsucc hS1 hSfamdef Φ Ψ hFcanon haffCanon hBpos hσfirst hσlastfirst
  obtain ⟨hΦcell, hΨcell, hΦmemTC, hΨmemC, hΦcontC, hΨcontTC, hAextStrictAtVertex⟩ :=
    stackLiftPhiCellCont hL0space hstack hcellOf_spec hsC hCeqC hF1contC hF2contC hFleC
      haffleC hcollapseC haff hcellTrans hFvalτ hσself hM hC0pos hC0gt hcarrier hFext0
      hFextTop hAext0 hAextTop hAextMid hAextStrict hFextStrict hbracket hPLuniqGen
      hboundCell hΦformula hΨformula hCanonCell
  obtain ⟨hAextSfam, hCanonConsec, hBoxSub, hRectFin⟩ := stackLiftBoxFin hcellOf_spec
    hcellTrans hFval haff hS1 hSval hcentVertex hFvalτ hσself hFnorm hAext0 hAextTop
    hAextMid hAextSucc hAextMono hAextStrict hAextStrictAtVertex hSfamdef hbracket hLspace hSfine
    hgraphfin
  obtain ⟨bpE, rec, F0, G0, hF0homeo, hToLpHomeo, hbpE, hrecU, htailrec, hheadrec,
    hF0G0, hG0F0, hF0cont, hG0cont, hF0rec, hpieceImg, hmemClosurePiece, hWUdecomp,
    hClosureSector, hClosureSection, hClosureBandSector, hClosureBandSection,
    hF0coe, hToLpcoe, hToLpSymmcoe⟩ :=
    stackLiftClosure u hstack hadapted bpS σfun hσlim
  -- The domain of the chart for the piece over `D`: points of the rectilinear
  -- triangulation whose straightened reconstruction lies in the closed piece.
  set Dom : ↥𝒟 → Set (EuclideanSpace ℝ (Fin N0) × ℝ) := fun D =>
    L.space ∩ {p | rec (Φ p) ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
      ⋃₀ TauCeti.stackCells D.val (θ D.val))} with hDomdef
  have hBoxOfL : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ), p ∈ L.space →
      p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0 := by
    rw [hLspace] at *
    intro p hp
    obtain ⟨C, hC, hpC⟩ := Set.mem_sUnion.mp hp
    rw [hCeqC C hC] at hpC
    obtain ⟨hp1hull, hp2band⟩ := TauCeti.mem_closedRegionBetween.mp hpC
    have hbound := hboundCell C hC p.1 hp1hull
    exact ⟨L0.convexHull_subset_space (hsC C hC) hp1hull,
      ⟨hbound.1.1.trans hp2band.1, hp2band.2.trans hbound.2.1.2⟩⟩
  have hCarrierMono := stackLiftCarrierMono (L := L) sC hsC aC bC hCeqC
  have hDomiff' : ∀ (D : ↥𝒟) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      q ∈ Dom D ↔ q ∈ L.space ∧ Fin.cons (Φ q).2 (bpE q.1) ∈
        closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by
    intro D q
    constructor
    · intro hq
      refine ⟨hq.1, ?_⟩
      have h1 : rec (Φ q) ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
          ⋃₀ TauCeti.stackCells D.val (θ D.val)) := hq.2
      have h2 := (hmemClosurePiece D (Φ q)).mp h1
      rwa [hΦfst q (hBoxOfL q hq.1).1 (hBoxOfL q hq.1).2] at h2
    · rintro ⟨hq1, hq2⟩
      refine ⟨hq1, ?_⟩
      rw [← hΦfst q (hBoxOfL q hq1).1 (hBoxOfL q hq1).2] at hq2
      exact (hmemClosurePiece D (Φ q)).mpr hq2
  have hDomFace := stackLiftDomFace hL0space hsC hCeqC haffleC hcollapseC hLfaces
    hBoxOfL hΦfst hΦcell hΦmemTC hCanonCell hcellOf_spec hbpE hFint hσself hFextMid
    hFextStrict hFextMono hstack hFval hcellMono hσcoh hcellTrans hFvalτ hDomiff' hWUdecomp
    hClosureSector hClosureSection hClosureBandSector hClosureBandSection
  have hSameCell := stackLiftSameCell hL0space hsC hCeqC haffleC hcollapseC hLfaces
    hBoxOfL hΦfst hΦcell hΦmemTC hCanonCell hcellOf_spec hbpE hFint hσself hFextMid
    hFextStrict hFextMono

  show Nonempty (MatchingClosureTriangulations
    (fun D : ↥𝒟 => A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
      ⋃₀ TauCeti.stackCells D.val (θ D.val)) 𝒜)
  obtain ⟨eTot, eTotHomeo, KD, hfTot, haffTot, heTotHomeo_apply, hKDdef, hKDspace,
    hpre, hLfin, hKDfin, hΦcontL, hΨcontU, hbpEcont, hrecΦcont⟩ :=
    stackLiftKD hL0space hLspace hDomFace hRectFin hLrestrict hLfaces hsC hCeqC
      hΦcontC hΨcontTC hF1contC hF2contC hbpE hbpScont hBoxOfL hrecU (fun D x hx => hx.1) hΦfst
  have hF0coeFn : ⇑hF0homeo = F0 := funext hF0coe
  have hToLpcoeFn : ⇑hToLpHomeo = WithLp.toLp 2 := funext hToLpcoe
  have hToLpSymmcoeFn : ⇑hToLpHomeo.symm = WithLp.ofLp := funext hToLpSymmcoe
  set hchart : ∀ D : ↥𝒟, (KD D).space ≃ₜ closure
      (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹' ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by
    intro D
    set wmap : ↥(closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val))) → (Fin (n + 1) → ℝ) :=
      fun z => WithLp.ofLp (F0 z.val) with hwmapdef
    have hwmap_cont : Continuous wmap :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
        (hF0cont.comp continuous_subtypeVal)
    have hwclose : ∀ z : ↥(closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val))),
        wmap z ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
          ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by
      intro z
      have e1 : F0 z.val ∈ closure (WithLp.toLp 2 '' ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
          ⋃₀ TauCeti.stackCells D.val (θ D.val))) := by
        have h2 : F0 z.val ∈ ⇑hF0homeo '' closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
            ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by exact ⟨z.val, z.property, congrFun hF0coeFn z.val⟩
        rw [Homeomorph.image_closure, hF0coeFn, hpieceImg D] at h2
        exact h2
      have e2 : WithLp.toLp 2 (wmap z) ∈ closure (WithLp.toLp 2 ''
          ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val))) := by
        have he : WithLp.toLp 2 (wmap z) = F0 z.val := by
          rw [hwmapdef]
        rw [he]
        exact e1
      have e4 : ⇑hToLpHomeo.symm '' (WithLp.toLp 2 ''
          ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val))) =
          (u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val) := by
        ext x
        constructor
        · rintro ⟨y, ⟨z', hz', rfl⟩, rfl⟩
          have hzz : ⇑hToLpHomeo.symm (WithLp.toLp 2 z') = z' := by
            rw [hToLpSymmcoeFn]
          rw [hzz]
          exact hz'
        · intro hx
          exact ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, by rw [hToLpSymmcoeFn]⟩
      have e3 : wmap z ∈ ⇑hToLpHomeo.symm '' closure (WithLp.toLp 2 ''
          ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val))) :=
        ⟨WithLp.toLp 2 (wmap z), e2, by rw [hToLpSymmcoeFn]⟩
      rw [Homeomorph.image_closure, e4] at e3
      exact e3
    have hwAcompact : IsCompact (u '' (WithLp.toLp 2 ⁻¹' A)) := by
      have hpre : IsCompact (WithLp.toLp 2 ⁻¹' A) := by
        have heq : WithLp.toLp 2 ⁻¹' A =
            (PiLp.homeomorph 2 (fun _ : Fin (n + 1) => ℝ)) '' A := by
          ext x
          constructor
          · intro hx
            exact ⟨WithLp.toLp 2 x, hx, WithLp.ofLp_toLp 2 x⟩
          · rintro ⟨y, hy, rfl⟩
            show WithLp.toLp 2 (WithLp.ofLp y) ∈ A
            rw [WithLp.toLp_ofLp]
            exact hy
        rw [heq]
        exact hA.image (PiLp.homeomorph 2 (fun _ : Fin (n + 1) => ℝ)).continuous
      exact hpre.image (LinearMap.continuous_of_finiteDimensional u.toLinearMap)
    have htailcont : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
      continuous_id.finTail
    have htailmem : ∀ z : ↥(closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val))),
        Fin.tail (wmap z) ∈ Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)) := by
      intro z
      have h1 : Fin.tail (wmap z) ∈ closure (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A))) := by
        have hsub : closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
            ⋃₀ TauCeti.stackCells D.val (θ D.val)) ⊆ Fin.tail ⁻¹'
            closure (Fin.tail '' ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
              ⋃₀ TauCeti.stackCells D.val (θ D.val))) :=
          closure_minimal (fun x hx => subset_closure ⟨x, hx, rfl⟩)
            (isClosed_closure.preimage htailcont)
        have h2 := hsub (hwclose z)
        exact closure_mono (Set.image_mono Set.inter_subset_left) h2
      rwa [(hwAcompact.image htailcont).isClosed.closure_eq] at h1
    set xhat : ↥(closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val))) → EuclideanSpace ℝ (Fin N0) :=
      fun z => (e0.symm ⟨WithLp.toLp 2 (Fin.tail (wmap z)),
        ⟨Fin.tail (wmap z), htailmem z, rfl⟩⟩).val with hxhatdef
    have hxhat_cont : Continuous xhat := by
      have h1 : Continuous (fun z => WithLp.toLp 2 (Fin.tail (wmap z))) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
          (htailcont.comp hwmap_cont)
      exact continuous_subtypeVal.comp (e0.symm.continuous.comp
        (h1.subtype_mk (fun z => (⟨Fin.tail (wmap z), htailmem z, rfl⟩ :
          WithLp.toLp 2 (Fin.tail (wmap z)) ∈
            WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)))))))
    have hbpExhat : ∀ z, bpE (xhat z) = Fin.tail (wmap z) := by
      intro z
      have hxK : xhat z ∈ K0.space :=
        (e0.symm ⟨WithLp.toLp 2 (Fin.tail (wmap z)), ⟨Fin.tail (wmap z), htailmem z, rfl⟩⟩).property
      rw [hbpE _ hxK]
      have h3 : bpS ⟨xhat z, hxK⟩ =
          WithLp.ofLp (e0 (e0.symm ⟨WithLp.toLp 2 (Fin.tail (wmap z)),
            ⟨Fin.tail (wmap z), htailmem z, rfl⟩⟩)).val := by
        rw [hbpS_def]
      rw [h3, Homeomorph.apply_symm_apply]
    have hxhatL0 : ∀ z, xhat z ∈ L0.space := by
      intro z
      rw [hL0space]
      exact (e0.symm ⟨WithLp.toLp 2 (Fin.tail (wmap z)),
        ⟨Fin.tail (wmap z), htailmem z, rfl⟩⟩).property
    have hw0Icc : ∀ z, wmap z 0 ∈ Set.Icc (-C0) C0 := by
      intro z
      have hwWA : wmap z ∈ u '' (WithLp.toLp 2 ⁻¹' A) := by
        have hcl : wmap z ∈ closure (u '' (WithLp.toLp 2 ⁻¹' A)) :=
          closure_mono Set.inter_subset_left (hwclose z)
        rwa [hwAcompact.isClosed.closure_eq] at hcl
      obtain ⟨y, hyA, hy⟩ := hwWA
      have h1 : |(u (WithLp.ofLp (WithLp.toLp 2 y))) 0| ≤ Mf := hMf _ hyA
      rw [WithLp.ofLp_toLp] at h1
      have h2 : (u y) 0 ∈ Set.Icc (-C0) C0 := by
        have habs := abs_le.mp h1
        constructor <;> linarith [hC0f]
      rwa [hy] at h2
    set q0map : ↥(closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val))) → EuclideanSpace ℝ (Fin N0) × ℝ :=
      fun z => (xhat z, wmap z 0) with hq0mapdef
    have hq0cont : Continuous q0map :=
      hxhat_cont.prodMk ((continuous_apply 0).comp hwmap_cont)
    have hΨq0L : ∀ z, Ψ (q0map z) ∈ L.space := by
      intro z
      apply hBoxSub
      · rw [hΨfst _ (hxhatL0 z) (hw0Icc z)]
        exact hxhatL0 z
      · obtain ⟨τ, hτhx, -⟩ :=
          Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior (hxhatL0 z)
        obtain ⟨hτ, hxτ⟩ := hτhx
        have hxhatK : xhat z ∈ K0.space := by
          rw [← hL0space]
          exact hxhatL0 z
        obtain ⟨l, hl1, hl2⟩ := hbracket (k (cellOf τ hτ)) (fun i => Fext τ hτ i (xhat z))
          (fun i j hij => hFextStrict τ hτ ⟨xhat z, hxhatK⟩ hxτ i j hij)
          (hFext0 τ hτ ⟨0, by omega⟩ rfl _) (hFextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl _)
          _ (hw0Icc z)
        have hΨmem : Ψ (q0map z) ∈ TauCeti.closedRegionBetween
            (Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
            (Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
            (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) := by
          rw [hΨformula _ (hxhatL0 z) (hw0Icc z) τ hτ l hxτ hl1 hl2]
          exact vertInterp_mem_closedRegionBetween
            (fun x hx => hAextMono τ hτ _ _ (by
              show l.val ≤ l.val + 1
              omega) x hx)
            (fun x hx => (hcollapseCanon τ hτ l x hx).symm)
            (TauCeti.mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hxτ, ⟨hl1, hl2⟩⟩)
        have hΨ1 : (Ψ (q0map z)).1 = xhat z := hΨfst _ (hxhatL0 z) (hw0Icc z)
        have hband := (TauCeti.mem_closedRegionBetween.mp hΨmem).2
        rw [hΨ1] at hband
        have hb1 := hAextBnd τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ (xhat z)
          (intrinsicInterior_subset hxτ)
        have hb2 := hAextBnd τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ (xhat z)
          (intrinsicInterior_subset hxτ)
        exact ⟨hb1.1.trans hband.1, hband.2.trans hb2.2⟩
    have hΦΨq0 : ∀ z, Φ (Ψ (q0map z)) = q0map z :=
      fun z => hΦΨ _ (hxhatL0 z) (hw0Icc z)
    have hrecq0 : ∀ z, rec (q0map z) = z.val := by
      intro z
      have h1 : F0 (rec (q0map z)) = F0 z.val := by
        rw [hF0rec, hbpExhat z, Fin.cons_self_tail]
      have h2 := congrArg G0 h1
      simpa only [hG0F0] using h2
    have hpDom : ∀ z, Ψ (q0map z) ∈ Dom D := by
      intro z
      show Ψ (q0map z) ∈ L.space ∩ {p | rec (Φ p) ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val))}
      refine ⟨hΨq0L z, ?_⟩
      show rec (Φ (Ψ (q0map z))) ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val))
      rw [hΦΨq0 z, hrecq0 z]
      exact z.property
    have hq0TC : ∀ z, q0map z ∈ ⋃ C : ↥(TauCeti.rectilinearCells Sfam),
        TauCeti.closedRegionBetween (F1C C.val C.property) (F2C C.val C.property)
          (convexHull ℝ ((sC C.val C.property) : Set (EuclideanSpace ℝ (Fin N0)))) := by
      intro z
      obtain ⟨C, hC, hΨC⟩ := Set.mem_sUnion.mp (hLspace ▸ hΨq0L z)
      refine Set.mem_iUnion.mpr ⟨⟨C, hC⟩, ?_⟩
      rw [← hΦΨq0 z]
      exact hΦmemTC C hC _ hΨC
    exact {
      toFun := fun x => ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩
      invFun := fun z => ⟨eTotHomeo (Ψ (q0map z)), by
        rw [hKDspace, heTotHomeo_apply]
        exact ⟨Ψ (q0map z), hpDom z, rfl⟩⟩
      left_inv := by
        intro x
        have hpD := hpre D x
        have hbox := hBoxOfL _ hpD.1
        have hw1 : wmap ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩ =
            Fin.cons (Φ (eTot.symm x.val)).2 (bpE (eTot.symm x.val).1) := by
          show WithLp.ofLp (F0 (rec (Φ (eTot.symm x.val)))) = _
          rw [hF0rec, WithLp.ofLp_toLp, hΦfst _ hbox.1 hbox.2]
        have hxhat1 : xhat ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩ = (eTot.symm x.val).1 := by
          have hpK : (eTot.symm x.val).1 ∈ K0.space := by
            rw [← hL0space]
            exact hbox.1
          have htail : Fin.tail (wmap ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩) =
              bpE (eTot.symm x.val).1 := by
            rw [hw1, Fin.tail_cons]
          have hsub : (⟨WithLp.toLp 2 (Fin.tail (wmap ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩)),
                ⟨Fin.tail (wmap _), htailmem _, rfl⟩⟩ :
                ↥(WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A))))) =
              e0 ⟨(eTot.symm x.val).1, hpK⟩ :=
            Subtype.ext ((congrArg (WithLp.toLp 2) htail).trans
              ((congrArg (WithLp.toLp 2) (hbpE _ hpK)).trans (WithLp.toLp_ofLp 2 _)))
          have key : e0.symm ⟨WithLp.toLp 2 (Fin.tail (wmap ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩)),
                ⟨Fin.tail (wmap _), htailmem _, rfl⟩⟩ = ⟨(eTot.symm x.val).1, hpK⟩ := by
            rw [hsub]
            exact Homeomorph.symm_apply_apply e0 ⟨(eTot.symm x.val).1, hpK⟩
          exact congrArg Subtype.val key
        have hq01 : q0map ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩ = Φ (eTot.symm x.val) := by
          show (xhat ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩,
            wmap ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩ 0) = _
          rw [hxhat1, hw1]
          simp only [Fin.cons_zero]
          exact Prod.ext (hΦfst _ hbox.1 hbox.2).symm rfl
        apply Subtype.ext
        show eTotHomeo (Ψ (q0map ⟨rec (Φ (eTot.symm x.val)), (hpre D x).2⟩)) = x.val
        rw [hq01, hΨΦ _ hbox.1 hbox.2, heTotHomeo_apply]
        exact LinearEquiv.apply_symm_apply eTot x.val
      right_inv := by
        intro z
        apply Subtype.ext
        show rec (Φ (eTot.symm (eTotHomeo (Ψ (q0map z))))) = z.val
        rw [heTotHomeo_apply, LinearEquiv.symm_apply_apply, hΦΨq0 z, hrecq0 z]
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuousOn_univ.mp (hrecΦcont.comp
          ((eTotHomeo.symm.continuous.comp continuous_subtypeVal).continuousOn.congr
            (fun x _ => by
              show eTot.symm x.val = eTotHomeo.symm x.val
              have h1 : eTotHomeo (eTot.symm x.val) = x.val := by
                rw [heTotHomeo_apply]
                exact LinearEquiv.apply_symm_apply eTot x.val
              conv_rhs => rw [← h1]
              exact (Homeomorph.symm_apply_apply eTotHomeo (eTot.symm x.val)).symm))
          (fun x _ => (hpre D x).1))
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact eTotHomeo.continuous.comp (continuousOn_univ.mp
          (hΨcontU.comp hq0cont.continuousOn (fun z _ => hq0TC z))) }
  have hchart_apply : ∀ (D : ↥𝒟) (x : (KD D).space),
      (hchart D x).val = rec (Φ (eTot.symm x.val)) := by
    intro D x
    show rec (Φ (eTot.symm x.val)) = rec (Φ (eTot.symm x.val))
    rfl
  refine ⟨⟨N0 + 1, KD, hKDfin, hchart, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact stackLiftGraphSemialgebraic (𝒜 := 𝒜) hstack hLspace hL0space hsC hCeqC haffleC hcollapseC
      hBoxOfL hΦfst hΦcell hΦmemTC hCanonCell hcellOf_spec hbpE
      (fun x => congrFun hbpS_def x) hFint hσself hFcont hFextMid hFext0 hFextTop
      hL0fin hgraph0 hRectFin
      (fun C hC E hE => hadapted C hC E hE A (Set.mem_insert A 𝒜)) hWUdecomp
      hmemClosurePiece hrecU hKDspace (fun D q => Iff.rfl) hchart_apply i
  · intro i B hB s hs
    simp only [hKDdef] at hs
    obtain ⟨σ, hσ, hsEq⟩ := Geometry.SimplicialComplex.mem_map_faces.mp hs
    obtain ⟨hσL, hσDom⟩ := Geometry.SimplicialComplex.mem_restrictConvexHull_faces.mp hσ
    have hσne : (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))).Nonempty := by
      obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hσL
      exact ⟨v, subset_convexHull ℝ _ hv⟩
    obtain ⟨p0, hp0⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hσne
    obtain ⟨B0, hB0D, E1, hE1mem, hE1all⟩ := hSameCell σ hσL p0 hp0
    have htransport : ∀ x : (KD i).space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (N0 + 1))))) →
        eTot.symm x.val ∈
          intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) := by
      intro x hx
      have h1 : ⇑eTot '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) =
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (N0 + 1)))) :=
        (LinearMap.image_convexHull eTot.toLinearMap _).trans (congrArg (convexHull ℝ) hsEq)
      have h2 : intrinsicInterior ℝ
            (⇑eTot '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) =
          ⇑eTot '' intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) :=
        (eTot.toAffineEquiv).intrinsicInterior_image _
      rw [← h1, h2] at hx
      obtain ⟨q, hq, hqx⟩ := hx
      rw [← hqx, LinearEquiv.symm_apply_apply]
      exact hq
    have hkey : ∀ (B' : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (q : EuclideanSpace ℝ (Fin N0) × ℝ), q ∈ L.space →
        (rec (Φ q) ∈ B' ↔ Fin.cons (Φ q).2 (bpE q.1) ∈ u '' (WithLp.toLp 2 ⁻¹' B')) := by
      intro B' q hqL
      have hbox := hBoxOfL q hqL
      have hΦq1 : (Φ q).1 = q.1 := hΦfst q hbox.1 hbox.2
      have hrecq : u (WithLp.ofLp (rec (Φ q))) = Fin.cons (Φ q).2 (bpE q.1) := by
        rw [hrecU, hΦq1]
      constructor
      · intro hrecB
        have h1 : WithLp.ofLp (rec (Φ q)) ∈ WithLp.toLp 2 ⁻¹' B' := by
          show WithLp.toLp 2 (WithLp.ofLp (rec (Φ q))) ∈ B'
          rwa [WithLp.toLp_ofLp]
        exact ⟨WithLp.ofLp (rec (Φ q)), h1, hrecq⟩
      · rintro ⟨y, hy, hyu⟩
        have h2 : WithLp.ofLp (rec (Φ q)) = y :=
          u.injective (by rw [hrecq]; exact hyu.symm)
        show rec (Φ q) ∈ B'
        rw [← WithLp.toLp_ofLp 2 (rec (Φ q)), h2]
        exact hy
    have hchartw : ∀ x : (KD i).space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (N0 + 1))))) →
        Fin.cons (Φ (eTot.symm x.val)).2 (bpE (eTot.symm x.val).1) ∈ E1 :=
      fun x hx => hE1all _ (htransport x hx)
    have hqLof : ∀ x : (KD i).space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (N0 + 1))))) →
        eTot.symm x.val ∈ L.space := by
      intro x hx
      exact (hσDom (intrinsicInterior_subset (htransport x hx))).1
    rcases hB with hBA | hBp
    · rcases hadapted B0 hB0D E1 hE1mem B (Set.mem_insert_of_mem A hBA) with hsub | hdisj
      · left
        rintro y ⟨x, hx, rfl⟩
        show (hchart i x).val ∈ B
        rw [hchart_apply]
        exact (hkey B _ (hqLof x hx)).2 (hsub (hchartw x hx))
      · right
        rw [Set.disjoint_left]
        rintro y ⟨x, hx, rfl⟩ hyB
        have hyB' : (hchart i x).val ∈ B := hyB
        rw [hchart_apply] at hyB'
        exact (Set.disjoint_left.mp hdisj (hchartw x hx)) ((hkey B _ (hqLof x hx)).1 hyB')
    · obtain ⟨j, hjB⟩ := hBp
      subst hjB
      rcases hadapted B0 hB0D E1 hE1mem A (Set.mem_insert A 𝒜) with hsubA | hdisjA
      · by_cases hBj : B0 = j.val
        · left
          rintro y ⟨x, hx, rfl⟩
          show (hchart i x).val ∈ A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
            ⋃₀ TauCeti.stackCells j.val (θ j.val)
          rw [hchart_apply]
          have hqL := hqLof x hx
          have hbox := hBoxOfL _ hqL
          refine ⟨(hkey A _ hqL).2 (hsubA (hchartw x hx)), ?_⟩
          show u (WithLp.ofLp (rec (Φ (eTot.symm x.val)))) ∈
            ⋃₀ TauCeti.stackCells j.val (θ j.val)
          have hrecq : u (WithLp.ofLp (rec (Φ (eTot.symm x.val)))) =
              Fin.cons (Φ (eTot.symm x.val)).2 (bpE (eTot.symm x.val).1) := by
            rw [hrecU, hΦfst _ hbox.1 hbox.2]
          rw [hrecq]
          exact Set.subset_sUnion_of_mem (hBj ▸ hE1mem) (hchartw x hx)
        · right
          rw [Set.disjoint_left]
          rintro y ⟨x, hx, rfl⟩ hyB
          have hyB' : (hchart i x).val ∈ A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
            ⋃₀ TauCeti.stackCells j.val (θ j.val) := hyB
          rw [hchart_apply] at hyB'
          have hqL := hqLof x hx
          have hbox := hBoxOfL _ hqL
          have hrecq : u (WithLp.ofLp (rec (Φ (eTot.symm x.val)))) =
              Fin.cons (Φ (eTot.symm x.val)).2 (bpE (eTot.symm x.val).1) := by
            rw [hrecU, hΦfst _ hbox.1 hbox.2]
          have hwU : Fin.cons (Φ (eTot.symm x.val)).2 (bpE (eTot.symm x.val).1) ∈
              ⋃₀ TauCeti.stackCells j.val (θ j.val) := by
            have h2 : u (WithLp.ofLp (rec (Φ (eTot.symm x.val)))) ∈
                ⋃₀ TauCeti.stackCells j.val (θ j.val) := hyB'.2
            rwa [hrecq] at h2
          have htail1 := TauCeti.tail_mem_of_mem_stackCells hE1mem (hchartw x hx)
          obtain ⟨E, hEj, hwE⟩ := Set.mem_sUnion.mp hwU
          have htail2 := TauCeti.tail_mem_of_mem_stackCells hEj hwE
          have hdisj : Disjoint B0 j.val :=
            hstack.base_cad.isPartition.pairwiseDisjoint hB0D j.property hBj
          exact (Set.disjoint_left.mp hdisj htail1) htail2
      · right
        rw [Set.disjoint_left]
        rintro y ⟨x, hx, rfl⟩ hyB
        have hyB' : (hchart i x).val ∈ A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
          ⋃₀ TauCeti.stackCells j.val (θ j.val) := hyB
        rw [hchart_apply] at hyB'
        exact (Set.disjoint_left.mp hdisjA (hchartw x hx))
          ((hkey A _ (hqLof x hx)).1 hyB'.1)
  · intro D1 D2 s hs t ht
    simp only [hKDdef] at hs ht
    obtain ⟨σ1, hσ1, hsEq⟩ := Geometry.SimplicialComplex.mem_map_faces.mp hs
    obtain ⟨σ2, hσ2, htEq⟩ := Geometry.SimplicialComplex.mem_map_faces.mp ht
    have hσ1L : σ1 ∈ L.faces :=
      (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.mp hσ1).1
    have hσ2L : σ2 ∈ L.faces :=
      (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.mp hσ2).1
    rw [← hsEq, ← htEq]
    have himg1 : ⇑eTot '' convexHull ℝ (σ1 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) =
        convexHull ℝ (⇑eTot '' (σ1 : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) :=
      LinearMap.image_convexHull eTot.toLinearMap _
    have himg2 : ⇑eTot '' convexHull ℝ (σ2 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) =
        convexHull ℝ (⇑eTot '' (σ2 : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) :=
      LinearMap.image_convexHull eTot.toLinearMap _
    have himg3 : ⇑eTot '' convexHull ℝ
        ((σ1 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ∩
          (σ2 : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) =
        convexHull ℝ (⇑eTot '' ((σ1 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ∩
          (σ2 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)))) :=
      LinearMap.image_convexHull eTot.toLinearMap _
    have hII : ⇑eTot '' ((σ1 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ∩
          (σ2 : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) =
        ⇑eTot '' (σ1 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ∩
          ⇑eTot '' (σ2 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) :=
      Set.InjOn.image_inter eTot.injective.injOn (Set.subset_univ _) (Set.subset_univ _)
    have hIIhull : ⇑eTot '' (convexHull ℝ (σ1 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ∩
          convexHull ℝ (σ2 : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) =
        ⇑eTot '' convexHull ℝ (σ1 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ∩
          ⇑eTot '' convexHull ℝ (σ2 : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) :=
      Set.InjOn.image_inter eTot.injective.injOn (Set.subset_univ _) (Set.subset_univ _)
    rw [← himg1, ← himg2, ← hII, ← hIIhull, ← himg3]
    exact Set.image_mono (L.inter_subset_convexHull hσ1L hσ2L)
  · intro D1 D2 x y
    constructor
    · intro hxy
      rw [hchart_apply, hchart_apply] at hxy
      have hpDom := hpre D1 x
      have hqDom := hpre D2 y
      have hbox1 := hBoxOfL _ hpDom.1
      have hbox2 := hBoxOfL _ hqDom.1
      have hcons : Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (Φ (eTot.symm x.val)).2
            (bpE (Φ (eTot.symm x.val)).1) =
          Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (Φ (eTot.symm y.val)).2
            (bpE (Φ (eTot.symm y.val)).1) := by
        have h1 := congrArg (fun z => u (WithLp.ofLp z)) hxy
        rwa [hrecU, hrecU] at h1
      have h2 : bpE (Φ (eTot.symm x.val)).1 = bpE (Φ (eTot.symm y.val)).1 := by
        have h := congrArg Fin.tail hcons
        simpa only [Fin.tail_cons] using h
      have hhead : (Φ (eTot.symm x.val)).2 = (Φ (eTot.symm y.val)).2 := by
        have h := congrArg (fun w : Fin (n + 1) → ℝ => w 0) hcons
        simpa only [Fin.cons_zero] using h
      have hΦ1 : (Φ (eTot.symm x.val)).1 = (eTot.symm x.val).1 :=
        hΦfst _ hbox1.1 hbox1.2
      have hΦ2 : (Φ (eTot.symm y.val)).1 = (eTot.symm y.val).1 :=
        hΦfst _ hbox2.1 hbox2.2
      rw [hΦ1, hΦ2] at h2
      have hpK : (eTot.symm x.val).1 ∈ K0.space := by
        rw [← hL0space]
        exact hbox1.1
      have hqK : (eTot.symm y.val).1 ∈ K0.space := by
        rw [← hL0space]
        exact hbox2.1
      have hpq1 : (eTot.symm x.val).1 = (eTot.symm y.val).1 := by
        rw [hbpE _ hpK, hbpE _ hqK] at h2
        have h4 : (e0 ⟨(eTot.symm x.val).1, hpK⟩).val =
            (e0 ⟨(eTot.symm y.val).1, hqK⟩).val := by
          calc (e0 ⟨(eTot.symm x.val).1, hpK⟩).val
              = WithLp.toLp 2 (bpS ⟨(eTot.symm x.val).1, hpK⟩) := by
                rw [hbpS_def]
            _ = WithLp.toLp 2 (bpS ⟨(eTot.symm y.val).1, hqK⟩) := by rw [h2]
            _ = (e0 ⟨(eTot.symm y.val).1, hqK⟩).val := by
                rw [hbpS_def]
        have h5 : e0 ⟨(eTot.symm x.val).1, hpK⟩ =
            e0 ⟨(eTot.symm y.val).1, hqK⟩ := Subtype.ext h4
        have h6 : (⟨(eTot.symm x.val).1, hpK⟩ : K0.space) =
            ⟨(eTot.symm y.val).1, hqK⟩ := e0.injective h5
        exact congrArg Subtype.val h6
      have hΦpq : Φ (eTot.symm x.val) = Φ (eTot.symm y.val) :=
        Prod.ext (hΦ1.trans (hpq1.trans hΦ2.symm)) hhead
      have hpq : eTot.symm x.val = eTot.symm y.val := by
        calc eTot.symm x.val = Ψ (Φ (eTot.symm x.val)) := (hΨΦ _ hbox1.1 hbox1.2).symm
          _ = Ψ (Φ (eTot.symm y.val)) := by rw [hΦpq]
          _ = eTot.symm y.val := hΨΦ _ hbox2.1 hbox2.2
      calc x.val = eTot (eTot.symm x.val) := (LinearEquiv.apply_symm_apply eTot x.val).symm
        _ = eTot (eTot.symm y.val) := by rw [hpq]
        _ = y.val := LinearEquiv.apply_symm_apply eTot y.val
    · intro hxy
      rw [hchart_apply, hchart_apply, hxy]
