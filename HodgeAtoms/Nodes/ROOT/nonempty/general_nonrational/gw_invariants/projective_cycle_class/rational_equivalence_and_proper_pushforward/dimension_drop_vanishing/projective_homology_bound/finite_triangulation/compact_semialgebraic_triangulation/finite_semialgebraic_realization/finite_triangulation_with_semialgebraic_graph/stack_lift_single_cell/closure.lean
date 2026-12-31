module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.matching_closure_triangulations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_semialgebraic_triangulation
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.SimplicialComplex.Barycentric
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Normed.Affine.Interpolation
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import Mathlib.Topology.ContinuousOn

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftClosure {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {𝒜 : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))}
    (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hadapted : ∀ C ∈ 𝒟, ∀ E ∈ TauCeti.stackCells C (θ C), ∀ B ∈ insert A 𝒜,
      E ⊆ u '' (WithLp.toLp 2 ⁻¹' B) ∨ Disjoint E (u '' (WithLp.toLp 2 ⁻¹' B)))
    {N0 : ℕ} {K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    (bpS : K0.space → (Fin n → ℝ))
    (σfun : ∀ (C : Set (Fin n → ℝ)), C ∈ 𝒟 → ∀ (B : Set (Fin n → ℝ)), B ∈ 𝒟 →
      B ⊆ closure C → Fin (k C) → Fin (k B))
    (hσlim : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (i : Fin (k C)) (x : B),
      Tendsto (θ C i) (comap Subtype.val (𝓝 x.val)) (𝓝 (θ B (σfun C hC B hB hsub i) x))) :
    ∃ (bpE : EuclideanSpace ℝ (Fin N0) → (Fin n → ℝ))
      (rec : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin (n + 1)))
      (F0 G0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (hF0homeo : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)))
      (hToLpHomeo : (Fin (n + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1))),
      (∀ (x : EuclideanSpace ℝ (Fin N0)) (hx : x ∈ K0.space),
      bpE x = bpS ⟨x, hx⟩) ∧
        (∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      u (WithLp.ofLp (rec q)) = Fin.cons q.2 (bpE q.1)) ∧
        (∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      Fin.tail (u (WithLp.ofLp (rec q))) = bpE q.1) ∧
        (∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      (u (WithLp.ofLp (rec q))) 0 = q.2) ∧
        (∀ (w : EuclideanSpace ℝ (Fin (n + 1))), F0 (G0 w) = w) ∧
        (∀ (z : EuclideanSpace ℝ (Fin (n + 1))), G0 (F0 z) = z) ∧
        (Continuous F0) ∧
        (Continuous G0) ∧
        (∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      F0 (rec q) = WithLp.toLp 2 (Fin.cons q.2 (bpE q.1))) ∧
        (∀ D : ↥𝒟, F0 '' (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) =
      WithLp.toLp 2 '' ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val))) ∧
        (∀ (D : ↥𝒟) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      rec q ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) ↔
      Fin.cons q.2 (bpE q.1) ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val))) ∧
        (∀ (D : ↥𝒟) (w : Fin (n + 1) → ℝ),
      w ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) ↔
      ∃ E ∈ TauCeti.stackCells D.val (θ D.val), E ⊆ u '' (WithLp.toLp 2 ⁻¹' A) ∧
        w ∈ closure E) ∧
        (∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (s : Fin (k D + 1)) (w : Fin (n + 1) → ℝ),
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectorSet (θ D) s) →
      ∀ (htail : Fin.tail w ∈ B),
      (∀ i : Fin (k D), i.castSucc < s →
        θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ ≤ w 0) ∧
      (∀ i : Fin (k D), s ≤ i.castSucc →
        w 0 ≤ θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩)) ∧
        (∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (i : Fin (k D)) (w : Fin (n + 1) → ℝ),
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectionSet (θ D) i) →
      ∀ (htail : Fin.tail w ∈ B),
      w 0 = θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩) ∧
        (∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (s : Fin (k D + 1)) (w : Fin (n + 1) → ℝ)
      (htail : Fin.tail w ∈ B),
      (∀ i : Fin (k D), i.castSucc < s →
        θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ ≤ w 0) →
      (∀ i : Fin (k D), s ≤ i.castSucc →
        w 0 ≤ θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩) →
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectorSet (θ D) s)) ∧
        (∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (i : Fin (k D)) (w : Fin (n + 1) → ℝ)
      (htail : Fin.tail w ∈ B),
      w 0 = θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ →
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectionSet (θ D) i)) ∧
        (∀ x, hF0homeo x = F0 x) ∧ (∀ x, hToLpHomeo x = WithLp.toLp 2 x) ∧
        (∀ x, hToLpHomeo.symm x = WithLp.ofLp x) := by
  classical
  set bpE : EuclideanSpace ℝ (Fin N0) → (Fin n → ℝ) := fun x =>
    if hx : x ∈ K0.space then bpS ⟨x, hx⟩ else 0 with hbpEdef
  set rec : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun q =>
    WithLp.toLp 2 (u.symm (Fin.cons q.2 (bpE q.1))) with hrecdef
  have hbpE : ∀ (x : EuclideanSpace ℝ (Fin N0)) (hx : x ∈ K0.space),
      bpE x = bpS ⟨x, hx⟩ := by
    intro x hx
    rw [hbpEdef]
    exact dif_pos hx
  have hrecU : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      u (WithLp.ofLp (rec q)) = Fin.cons q.2 (bpE q.1) := by
    intro q
    rw [hrecdef]
    simp [WithLp.ofLp_toLp]
  have htailrec : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      Fin.tail (u (WithLp.ofLp (rec q))) = bpE q.1 := by
    intro q
    rw [hrecU]
    exact Fin.tail_cons _ _
  have hheadrec : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      (u (WithLp.ofLp (rec q))) 0 = q.2 := by
    intro q
    rw [hrecU]
    exact Fin.cons_zero _ _
  -- The forward transform on the ambient Euclidean space and its inverse.
  set F0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z => WithLp.toLp 2 (u (WithLp.ofLp z)) with hF0def
  set G0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w => WithLp.toLp 2 (u.symm (WithLp.ofLp w)) with hG0def
  have hF0G0 : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), F0 (G0 w) = w := by
    intro w
    rw [hF0def, hG0def]
    simp [WithLp.ofLp_toLp, WithLp.toLp_ofLp]
  have hG0F0 : ∀ (z : EuclideanSpace ℝ (Fin (n + 1))), G0 (F0 z) = z := by
    intro z
    rw [hF0def, hG0def]
    simp [WithLp.ofLp_toLp, WithLp.toLp_ofLp]
  have hF0cont : Continuous F0 := by
    rw [hF0def]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (n + 1) => ℝ)).comp
      ((LinearMap.continuous_of_finiteDimensional u.toLinearMap).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℝ)))
  have hG0cont : Continuous G0 := by
    rw [hG0def]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (n + 1) => ℝ)).comp
      ((LinearMap.continuous_of_finiteDimensional u.symm.toLinearMap).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℝ)))
  have hF0rec : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      F0 (rec q) = WithLp.toLp 2 (Fin.cons q.2 (bpE q.1)) := by
    intro q
    rw [hF0def, hrecdef]
    simp [WithLp.ofLp_toLp]
  set hF0homeo : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    ⟨⟨F0, G0, hG0F0, hF0G0⟩, hF0cont, hG0cont⟩ with hhF0def
  set hToLpHomeo : (Fin (n + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    ⟨⟨WithLp.toLp 2, fun x => WithLp.ofLp x, fun y => by simp, fun x => by simp⟩,
      PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ), PiLp.continuous_ofLp _ _⟩ with hhToLpdef
  have hpieceImg : ∀ D : ↥𝒟, F0 '' (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) =
      WithLp.toLp 2 '' ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by
    intro D
    ext w
    constructor
    · rintro ⟨z, ⟨hzA, hzU⟩, rfl⟩
      refine ⟨u (WithLp.ofLp z), ⟨?_, hzU⟩, rfl⟩
      exact ⟨WithLp.ofLp z, by show WithLp.toLp 2 (WithLp.ofLp z) ∈ A; rw [WithLp.toLp_ofLp]; exact hzA, rfl⟩
    · rintro ⟨y, ⟨⟨x, hxA, hxeq⟩, hyU⟩, rfl⟩
      refine ⟨WithLp.toLp 2 x, ⟨hxA, ?_⟩, ?_⟩
      · show u (WithLp.ofLp (WithLp.toLp 2 x)) ∈
          ⋃₀ TauCeti.stackCells D.val (θ D.val)
        rw [WithLp.ofLp_toLp, hxeq]
        exact hyU
      · show WithLp.toLp 2 (u (WithLp.ofLp (WithLp.toLp 2 x))) = WithLp.toLp 2 y
        rw [WithLp.ofLp_toLp, hxeq]
  have hmemClosurePiece : ∀ (D : ↥𝒟) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      rec q ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) ↔
      Fin.cons q.2 (bpE q.1) ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by
    intro D q
    have e1 : rec q ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
          ⋃₀ TauCeti.stackCells D.val (θ D.val)) ↔
        F0 (rec q) ∈ closure (F0 '' (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
          ⋃₀ TauCeti.stackCells D.val (θ D.val))) := by
      constructor
      · intro h
        show ⇑hF0homeo (rec q) ∈ closure (⇑hF0homeo '' (A ∩
          (fun x => u (WithLp.ofLp x)) ⁻¹' ⋃₀ TauCeti.stackCells D.val (θ D.val)))
        rw [← Homeomorph.image_closure hF0homeo]
        exact ⟨rec q, h, rfl⟩
      · intro h
        have h2 : F0 (rec q) ∈ ⇑hF0homeo '' closure
            (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹' ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by
          rw [Homeomorph.image_closure]
          exact h
        obtain ⟨z, hz, hzeq⟩ := h2
        have hzz : z = rec q := by
          have hzeq' : F0 z = F0 (rec q) := hzeq
          have h3 := congrArg G0 hzeq'
          rw [hG0F0, hG0F0] at h3
          exact h3
        rwa [hzz] at hz
    have e2 : WithLp.toLp 2 (Fin.cons q.2 (bpE q.1)) ∈
          closure (WithLp.toLp 2 '' ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
            ⋃₀ TauCeti.stackCells D.val (θ D.val))) ↔
        Fin.cons q.2 (bpE q.1) ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
          ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by
      constructor
      · intro h
        have h2 : WithLp.toLp 2 (Fin.cons q.2 (bpE q.1)) ∈ ⇑hToLpHomeo '' closure
            ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val)) := by
          rw [Homeomorph.image_closure]
          exact h
        obtain ⟨z, hz, hzeq⟩ := h2
        have hzz : z = Fin.cons q.2 (bpE q.1) := by
          have hzeq' : WithLp.toLp 2 z = WithLp.toLp 2 (Fin.cons q.2 (bpE q.1)) := hzeq
          have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => WithLp.ofLp w) hzeq'
          rwa [WithLp.ofLp_toLp, WithLp.ofLp_toLp] at h3
        rwa [hzz] at hz
      · intro h
        show ⇑hToLpHomeo (Fin.cons q.2 (bpE q.1)) ∈ closure (⇑hToLpHomeo ''
          ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val)))
        rw [← Homeomorph.image_closure hToLpHomeo]
        exact ⟨Fin.cons q.2 (bpE q.1), h, rfl⟩
    rw [e1, hpieceImg D, hF0rec q]
    exact e2
  -- The closure of a transformed piece is the union of closures of its cells in `W`.
  have hWUdecomp : ∀ (D : ↥𝒟) (w : Fin (n + 1) → ℝ),
      w ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) ↔
      ∃ E ∈ TauCeti.stackCells D.val (θ D.val), E ⊆ u '' (WithLp.toLp 2 ⁻¹' A) ∧
        w ∈ closure E := by
    intro D w
    have hEq : (u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val) =
        ⋃₀ {E ∈ TauCeti.stackCells D.val (θ D.val) | E ⊆ u '' (WithLp.toLp 2 ⁻¹' A)} := by
      ext y
      constructor
      · rintro ⟨hyW, hyU⟩
        obtain ⟨E, hE, hyE⟩ := Set.mem_sUnion.mp hyU
        have hEsub : E ⊆ u '' (WithLp.toLp 2 ⁻¹' A) := by
          rcases hadapted D.val D.property E hE A (Set.mem_insert_iff.mpr (Or.inl rfl)) with h | h
          · exact h
          · exact absurd hyW (Set.disjoint_left.mp h hyE)
        exact Set.mem_sUnion.mpr ⟨E, ⟨hE, hEsub⟩, hyE⟩
      · rintro ⟨E, ⟨hE, hEsub⟩, hyE⟩
        exact ⟨hEsub hyE, Set.mem_sUnion.mpr ⟨E, hE, hyE⟩⟩
    have hfin : {E ∈ TauCeti.stackCells D.val (θ D.val) |
        E ⊆ u '' (WithLp.toLp 2 ⁻¹' A)}.Finite :=
      (TauCeti.finite_stackCells D.val (θ D.val)).subset (fun E hE => hE.1)
    constructor
    · intro hw
      rw [hEq, hfin.closure_sUnion] at hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨Ef, hEfmem, hwE⟩ := hw
      exact ⟨Ef, hEfmem.1, hEfmem.2, hwE⟩
    · rintro ⟨E, hE, hEsub, hwE⟩
      rw [hEq]
      refine closure_mono ?_ hwE
      intro y hyE
      exact Set.mem_sUnion.mpr ⟨E, ⟨hE, hEsub⟩, hyE⟩
  -- A limit of points of a sector over `D` lies in the limit band over `B`.
  have hClosureSector : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (s : Fin (k D + 1)) (w : Fin (n + 1) → ℝ),
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectorSet (θ D) s) →
      ∀ (htail : Fin.tail w ∈ B),
      (∀ i : Fin (k D), i.castSucc < s →
        θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ ≤ w 0) ∧
      (∀ i : Fin (k D), s ≤ i.castSucc →
        w 0 ≤ θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩) := by
    intro D hD B hB hsub s w hw htail
    obtain ⟨u, humem, hulim⟩ := mem_closure_iff_seq_limit.mp hw
    have htailm : ∀ m, Fin.tail (u m) ∈ D :=
      fun m => Classical.choose (TauCeti.mem_image_cylinder.mp (humem m))
    have hsec : ∀ m, (⟨Fin.tail (u m), htailm m⟩, (u m) 0) ∈
        TauCeti.sectorSet (θ D) s := by
      intro m
      exact Classical.choose_spec (TauCeti.mem_image_cylinder.mp (humem m))
    have htendtail : Tendsto (fun m => Fin.tail (u m)) atTop (𝓝 (Fin.tail w)) :=
      (continuous_id.finTail.tendsto w).comp hulim
    have hlim0 : Tendsto (fun m => (u m) 0) atTop (𝓝 (w 0)) :=
      ((continuous_apply 0).tendsto w).comp hulim
    have hlimi : ∀ i : Fin (k D), Tendsto (fun m => θ D i ⟨Fin.tail (u m), htailm m⟩) atTop
        (𝓝 (θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩)) :=
      fun i => (hσlim D hD B hB hsub i ⟨Fin.tail w, htail⟩).comp
        (tendsto_comap_iff.mpr htendtail)
    refine ⟨fun i hi => le_of_tendsto_of_tendsto' (hlimi i) hlim0 (fun m => ?_),
      fun i hi => le_of_tendsto_of_tendsto' hlim0 (hlimi i) (fun m => ?_)⟩
    · exact ((TauCeti.mem_sectorSet.mp (hsec m)).1 i hi).le
    · exact ((TauCeti.mem_sectorSet.mp (hsec m)).2 i hi).le
  -- A limit of points of a section over `D` lies on the limit section over `B`.
  have hClosureSection : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (i : Fin (k D)) (w : Fin (n + 1) → ℝ),
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectionSet (θ D) i) →
      ∀ (htail : Fin.tail w ∈ B),
      w 0 = θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ := by
    intro D hD B hB hsub i w hw htail
    obtain ⟨u, humem, hulim⟩ := mem_closure_iff_seq_limit.mp hw
    have htailm : ∀ m, Fin.tail (u m) ∈ D :=
      fun m => Classical.choose (TauCeti.mem_image_cylinder.mp (humem m))
    have hsec : ∀ m, (⟨Fin.tail (u m), htailm m⟩, (u m) 0) ∈
        TauCeti.sectionSet (θ D) i := by
      intro m
      exact Classical.choose_spec (TauCeti.mem_image_cylinder.mp (humem m))
    have htendtail : Tendsto (fun m => Fin.tail (u m)) atTop (𝓝 (Fin.tail w)) :=
      (continuous_id.finTail.tendsto w).comp hulim
    have hlim0 : Tendsto (fun m => (u m) 0) atTop (𝓝 (w 0)) :=
      ((continuous_apply 0).tendsto w).comp hulim
    have hlimi : Tendsto (fun m => θ D i ⟨Fin.tail (u m), htailm m⟩) atTop
        (𝓝 (θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩)) :=
      (hσlim D hD B hB hsub i ⟨Fin.tail w, htail⟩).comp (tendsto_comap_iff.mpr htendtail)
    have hlim0' : Tendsto (fun m => θ D i ⟨Fin.tail (u m), htailm m⟩) atTop (𝓝 (w 0)) :=
      hlim0.congr (fun m => (TauCeti.mem_sectionSet.mp (hsec m)).symm)
    exact (tendsto_nhds_unique hlimi hlim0').symm
  -- A point in the limit band over `B` is a limit of points of the sector over `D`.
  have hClosureBandSector : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (s : Fin (k D + 1)) (w : Fin (n + 1) → ℝ)
      (htail : Fin.tail w ∈ B),
      (∀ i : Fin (k D), i.castSucc < s →
        θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ ≤ w 0) →
      (∀ i : Fin (k D), s ≤ i.castSucc →
        w 0 ≤ θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩) →
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectorSet (θ D) s) := by
    intro D hD B hB hsub s w htail hlowD hupD
    obtain ⟨y, hyD, hylim⟩ := mem_closure_iff_seq_limit.mp (hsub htail)
    set yD : ℕ → ↥D := fun m => ⟨y m, hyD m⟩ with hyDdef
    have hθlim : ∀ i : Fin (k D), Tendsto (fun m => θ D i (yD m)) atTop
        (𝓝 (θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩)) :=
      fun i => (hσlim D hD B hB hsub i ⟨Fin.tail w, htail⟩).comp
        (tendsto_comap_iff.mpr hylim)
    have hmonoθ : ∀ (m : ℕ) (i j : Fin (k D)), i ≤ j → θ D i (yD m) ≤ θ D j (yD m) :=
      fun m i j hij => ((hstack.stack D hD).strictMono (yD m)).monotone hij
    have hstrictθ : ∀ (m : ℕ) (i j : Fin (k D)), i < j → θ D i (yD m) < θ D j (yD m) :=
      fun m i j hij => (hstack.stack D hD).strictMono (yD m) hij
    have hcmtend : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have key : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 (w 0)) ∧
        ∀ m, (yD m, t m) ∈ TauCeti.sectorSet (θ D) s := by
      by_cases hk0 : k D = 0
      · refine ⟨fun _ => w 0, tendsto_const_nhds, fun m => ?_⟩
        refine TauCeti.mem_sectorSet.mpr ⟨fun i _ => ?_, fun i _ => ?_⟩ <;>
          · have h1 := i.isLt
            omega
      by_cases hs0 : s.val = 0
      · have hkD : 0 < k D := Nat.pos_of_ne_zero hk0
        set i0 : Fin (k D) := ⟨0, hkD⟩ with hi0def
        set δ : ℝ := θ B (σfun D hD B hB hsub i0) ⟨Fin.tail w, htail⟩ - w 0 with hδdef
        have hδnn : 0 ≤ δ := by
          rw [hδdef]
          have h := hupD i0 (by show s.val ≤ 0; omega)
          linarith
        refine ⟨fun m => θ D i0 (yD m) - δ - 1 / ((m : ℝ) + 1), ?_, fun m => ?_⟩
        · have h := ((hθlim i0).sub_const δ).sub hcmtend
          have heq : θ B (σfun D hD B hB hsub i0) ⟨Fin.tail w, htail⟩ - δ - 0 = w 0 := by
            rw [hδdef]
            ring
          rwa [heq] at h
        · refine TauCeti.mem_sectorSet.mpr ⟨fun i hi => ?_, fun i _ => ?_⟩
          · exfalso
            have h1 : i.val < s.val := hi
            omega
          · have hlt : θ D i0 (yD m) - δ - 1 / ((m : ℝ) + 1) < θ D i0 (yD m) := by
              have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) :=
                one_div_pos.mpr (by positivity)
              linarith [hδnn, hpos]
            exact hlt.trans_le (hmonoθ m i0 i (by show (0 : ℕ) ≤ i.val; omega))
      by_cases hstop : s.val = k D
      · have hkD : 0 < k D := Nat.pos_of_ne_zero hk0
        set ilast : Fin (k D) := ⟨k D - 1, by omega⟩ with hilastdef
        set δ : ℝ := w 0 - θ B (σfun D hD B hB hsub ilast) ⟨Fin.tail w, htail⟩ with hδdef
        have hδnn : 0 ≤ δ := by
          rw [hδdef]
          have h := hlowD ilast (by show k D - 1 < s.val; omega)
          linarith
        refine ⟨fun m => θ D ilast (yD m) + δ + 1 / ((m : ℝ) + 1), ?_, fun m => ?_⟩
        · have h := ((hθlim ilast).add_const δ).add hcmtend
          have heq : θ B (σfun D hD B hB hsub ilast) ⟨Fin.tail w, htail⟩ + δ + 0 = w 0 := by
            rw [hδdef]
            ring
          rwa [heq] at h
        · refine TauCeti.mem_sectorSet.mpr ⟨fun i _ => ?_, fun i hi => ?_⟩
          · have hlt : θ D ilast (yD m) < θ D ilast (yD m) + δ + 1 / ((m : ℝ) + 1) := by
              have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) :=
                one_div_pos.mpr (by positivity)
              linarith [hδnn, hpos]
            exact (hmonoθ m i ilast (by
              show i.val ≤ k D - 1
              have h1 := i.isLt
              omega)).trans_lt hlt
          · exfalso
            have h1 : s.val ≤ i.val := hi
            have h2 := i.isLt
            omega
      · -- Middle sector: interpolate between the adjacent limit values.
        have hslt : s.val < k D := by
          have h1 := s.isLt
          omega
        have hspos : 0 < s.val := Nat.pos_of_ne_zero hs0
        set il : Fin (k D) := ⟨s.val - 1, by omega⟩ with hildef
        set iu : Fin (k D) := ⟨s.val, hslt⟩ with hiudef
        set L : ℝ := θ B (σfun D hD B hB hsub il) ⟨Fin.tail w, htail⟩ with hLdef
        set U : ℝ := θ B (σfun D hD B hB hsub iu) ⟨Fin.tail w, htail⟩ with hUdef
        have hLw : L ≤ w 0 := hlowD il (by show s.val - 1 < s.val; omega)
        have hwU : w 0 ≤ U := hupD iu (by show s.val ≤ s.val; omega)
        have hdiffpos : ∀ m, 0 < θ D iu (yD m) - θ D il (yD m) := by
          intro m
          have h := hstrictθ m il iu (by show s.val - 1 < s.val; omega)
          linarith
        by_cases hLU : L < U
        · set φ : ℝ := (w 0 - L) / (U - L) with hφdef
          have hφ0 : 0 ≤ φ := by
            rw [hφdef]
            exact div_nonneg (by linarith) (by linarith)
          have hφ1 : φ ≤ 1 := by
            rw [hφdef]
            rw [div_le_one (by linarith : (0 : ℝ) < U - L)]
            linarith
          have hφUL : φ * (U - L) = w 0 - L := by
            rw [hφdef]
            exact div_mul_cancel₀ (w 0 - L) (sub_ne_zero.mpr (ne_of_lt hLU).symm)
          have hφmtend : Tendsto
              (fun m : ℕ => φ * (1 - 1 / ((m : ℝ) + 1)) + (1 / ((m : ℝ) + 1)) / 2)
              atTop (𝓝 φ) := by
            have h1 : Tendsto (fun _ : ℕ => (φ : ℝ)) atTop (𝓝 φ) := tendsto_const_nhds
            have h2 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 1)) atTop
                (𝓝 (1 - 0)) := tendsto_const_nhds.sub hcmtend
            have h := (h1.mul h2).add (hcmtend.div_const 2)
            simpa using h
          refine ⟨fun m => θ D il (yD m) + (φ * (1 - 1 / ((m : ℝ) + 1)) +
            (1 / ((m : ℝ) + 1)) / 2) * (θ D iu (yD m) - θ D il (yD m)), ?_, fun m => ?_⟩
          · have h := (hθlim il).add (hφmtend.mul ((hθlim iu).sub (hθlim il)))
            have heq : L + φ * (U - L) = w 0 := by
              rw [hφUL]
              ring
            rwa [heq] at h
          · have hcmpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) :=
              one_div_pos.mpr (by positivity)
            have hcm1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
              have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              linarith
            have hφmpos : 0 < φ * (1 - 1 / ((m : ℝ) + 1)) + (1 / ((m : ℝ) + 1)) / 2 := by
              have h1 : 0 ≤ φ * (1 - 1 / ((m : ℝ) + 1)) :=
                mul_nonneg hφ0 (by linarith)
              linarith
            have hφmlt : φ * (1 - 1 / ((m : ℝ) + 1)) + (1 / ((m : ℝ) + 1)) / 2 < 1 := by
              have h2 : (φ - 1) * (1 - 1 / ((m : ℝ) + 1)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hcm1])
              have h3 : φ * (1 - 1 / ((m : ℝ) + 1)) + (1 / ((m : ℝ) + 1)) / 2 - 1 =
                  (φ - 1) * (1 - 1 / ((m : ℝ) + 1)) - (1 / ((m : ℝ) + 1)) / 2 := by ring
              linarith [h2, h3, hcmpos]
            refine TauCeti.mem_sectorSet.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
            · have h1 : θ D i (yD m) ≤ θ D il (yD m) :=
                hmonoθ m i il (by
                  show i.val ≤ s.val - 1
                  have h2 : i.val < s.val := hi
                  omega)
              have h2 : θ D il (yD m) < θ D il (yD m) + (φ * (1 - 1 / ((m : ℝ) + 1)) +
                  (1 / ((m : ℝ) + 1)) / 2) * (θ D iu (yD m) - θ D il (yD m)) := by
                have h3 := mul_pos hφmpos (hdiffpos m)
                linarith
              exact h1.trans_lt h2
            · have h1 : θ D iu (yD m) ≤ θ D i (yD m) :=
                hmonoθ m iu i (by
                  show s.val ≤ i.val
                  have h2 : s.val ≤ i.val := hi
                  omega)
              have h2 : (φ * (1 - 1 / ((m : ℝ) + 1)) + (1 / ((m : ℝ) + 1)) / 2) *
                  (θ D iu (yD m) - θ D il (yD m)) < θ D iu (yD m) - θ D il (yD m) := by
                have h3 := mul_lt_mul_of_pos_right hφmlt (hdiffpos m)
                simpa using h3
              have h4 : θ D il (yD m) + (φ * (1 - 1 / ((m : ℝ) + 1)) +
                  (1 / ((m : ℝ) + 1)) / 2) * (θ D iu (yD m) - θ D il (yD m)) <
                  θ D iu (yD m) := by linarith [h2]
              exact h4.trans_le h1
        · have hLUeq : L = U := le_antisymm (by linarith [hLw, hwU]) (by linarith [hLw, hwU])
          have hw0 : w 0 = L := by linarith [hLw, hwU, hLUeq]
          refine ⟨fun m => θ D il (yD m) + (1 / ((m : ℝ) + 1)) / 2 *
            (θ D iu (yD m) - θ D il (yD m)), ?_, fun m => ?_⟩
          · have h := (hθlim il).add ((hcmtend.div_const 2).mul ((hθlim iu).sub (hθlim il)))
            simp only [zero_div, zero_mul, add_zero] at h
            rwa [hw0]
          · have hcmpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) :=
              one_div_pos.mpr (by positivity)
            have hcm1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
              have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              linarith
            refine TauCeti.mem_sectorSet.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
            · have h1 : θ D i (yD m) ≤ θ D il (yD m) :=
                hmonoθ m i il (by
                  show i.val ≤ s.val - 1
                  have h2 : i.val < s.val := hi
                  omega)
              have h2 : θ D il (yD m) < θ D il (yD m) + (1 / ((m : ℝ) + 1)) / 2 *
                  (θ D iu (yD m) - θ D il (yD m)) := by
                have h3 := mul_pos (by linarith : (0 : ℝ) < (1 / ((m : ℝ) + 1)) / 2) (hdiffpos m)
                linarith
              exact h1.trans_lt h2
            · have h1 : θ D iu (yD m) ≤ θ D i (yD m) :=
                hmonoθ m iu i (by
                  show s.val ≤ i.val
                  have h2 : s.val ≤ i.val := hi
                  omega)
              have h2 : (1 / ((m : ℝ) + 1)) / 2 * (θ D iu (yD m) - θ D il (yD m)) <
                  θ D iu (yD m) - θ D il (yD m) := by
                have h3 := mul_lt_mul_of_pos_right
                  (show (1 / ((m : ℝ) + 1)) / 2 < 1 by linarith [hcm1]) (hdiffpos m)
                simpa using h3
              have h4 : θ D il (yD m) + (1 / ((m : ℝ) + 1)) / 2 *
                  (θ D iu (yD m) - θ D il (yD m)) < θ D iu (yD m) := by linarith [h2]
              exact h4.trans_le h1
    obtain ⟨t, htend, hsec⟩ := key
    refine mem_closure_iff_seq_limit.mpr ⟨fun m => TauCeti.cylinder D (yD m, t m),
      fun m => ⟨(yD m, t m), hsec m, rfl⟩, ?_⟩
    have h : Tendsto (fun m => Fin.cons (t m) (y m)) atTop
        (𝓝 (Fin.cons (w 0) (Fin.tail w))) := htend.finCons hylim
    rw [Fin.cons_self_tail] at h
    simp only [TauCeti.cylinder_def, hyDdef]
    simpa only [hyDdef] using h
  -- A point on the limit section over `B` is a limit of points of the section over `D`.
  have hClosureBandSection : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (i : Fin (k D)) (w : Fin (n + 1) → ℝ)
      (htail : Fin.tail w ∈ B),
      w 0 = θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ →
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectionSet (θ D) i) := by
    intro D hD B hB hsub i w htail hw0
    obtain ⟨y, hyD, hylim⟩ := mem_closure_iff_seq_limit.mp (hsub htail)
    set yD : ℕ → ↥D := fun m => ⟨y m, hyD m⟩ with hyDdef
    have hlimi : Tendsto (fun m => θ D i (yD m)) atTop
        (𝓝 (θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩)) :=
      (hσlim D hD B hB hsub i ⟨Fin.tail w, htail⟩).comp
        (tendsto_comap_iff.mpr hylim)
    refine mem_closure_iff_seq_limit.mpr ⟨fun m => TauCeti.cylinder D (yD m, θ D i (yD m)),
      fun m => ⟨(yD m, θ D i (yD m)), TauCeti.mem_sectionSet.mpr rfl, rfl⟩, ?_⟩
    have h : Tendsto (fun m => Fin.cons (θ D i (yD m)) (y m)) atTop
        (𝓝 (Fin.cons (θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩) (Fin.tail w))) :=
      hlimi.finCons hylim
    rw [← hw0, Fin.cons_self_tail] at h
    simp only [TauCeti.cylinder_def, hyDdef]
    simpa only [hyDdef] using h
  exact ⟨bpE, rec, F0, G0, hF0homeo, hToLpHomeo, hbpE, hrecU, htailrec, hheadrec,
    hF0G0, hG0F0, hF0cont, hG0cont, hF0rec, hpieceImg, hmemClosurePiece, hWUdecomp,
    hClosureSector, hClosureSection, hClosureBandSector, hClosureBandSection,
    fun x => by rw [hhF0def]; exact rfl, fun x => by rw [hhToLpdef]; exact rfl,
    fun x => by rw [hhToLpdef]; exact rfl⟩

end HodgeAtoms
