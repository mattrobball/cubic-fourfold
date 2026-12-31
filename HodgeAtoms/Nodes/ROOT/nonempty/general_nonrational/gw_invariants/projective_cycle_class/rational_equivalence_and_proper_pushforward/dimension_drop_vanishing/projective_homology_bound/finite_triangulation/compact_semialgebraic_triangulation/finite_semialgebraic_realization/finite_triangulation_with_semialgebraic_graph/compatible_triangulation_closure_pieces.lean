module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.matching_closure_triangulations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_semialgebraic_triangulation

@[expose] public section

open Set Topology

namespace HodgeAtoms

/-- Glue the matching finite triangulations of the closures along common
faces. Their maps on the intersections agree and have no further identifications. -/
@[blueprint "compatible_triangulation_closure_pieces"]
theorem compatible_triangulation_closure_pieces {M : ℕ} {ι : Type*} [Fintype ι]
    (A : Set (EuclideanSpace ℝ (Fin M)))
    (Pieces : ι → Set (EuclideanSpace ℝ (Fin M)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin M))))
    (hA : IsCompact A)
    (hcover : A = ⋃ i, Pieces i)
    (hdisj : Pairwise (Function.onFun Disjoint Pieces))
    (hUnion : A = ⋃ i, closure (Pieces i))
    (h : Nonempty (MatchingClosureTriangulations Pieces 𝒜)) :
    HasCompatibleSemialgebraicTriangulation A 𝒜 := by
  obtain ⟨d⟩ := h
  classical
  -- The glued complex: faces are the union of the local faces.
  let K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d.N)) :=
    { faces := ⋃ i, (d.K i).faces
      isRelLowerSet_faces :=
        IsRelLowerSet.iUnion fun i => (d.K i).isRelLowerSet_faces
      indep := by
        intro s hs
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
        exact (d.K i).indep hi
      inter_subset_convexHull := by
        intro s t hs ht
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
        exact d.commonFace i j s hi t hj }
  have hKmem : ∀ x : EuclideanSpace ℝ (Fin d.N),
      x ∈ K.space ↔ ∃ i, x ∈ (d.K i).space := by
    intro x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
      have hs' : s ∈ ⋃ i, (d.K i).faces := hs
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs'
      exact ⟨i, Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hi, hxs⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hi
      have hs' : s ∈ K.faces := Set.mem_iUnion.mpr ⟨i, hs⟩
      exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs', hxs⟩
  have hKspace : K.space = ⋃ i, (d.K i).space := by
    ext x
    rw [hKmem x]
    exact Set.mem_iUnion.symm
  have hKi_compact : ∀ i, IsCompact (d.K i).space := by
    intro i
    have hspace : (d.K i).space =
        ⋃ s ∈ (d.K i).faces, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d.N))) := rfl
    rw [hspace]
    exact (d.finite i).isCompact_biUnion fun s _ =>
      Set.Finite.isCompact_convexHull ℝ (Finset.finite_toSet s)
  have hex : ∀ x : K.space, ∃ i, ∃ xi : (d.K i).space, xi.val = x.val := by
    intro x
    obtain ⟨i, hi⟩ := (hKmem x.val).mp x.property
    exact ⟨i, ⟨x.val, hi⟩, rfl⟩
  choose idx xi hxi using hex
  have hclosure_sub : ∀ i, closure (Pieces i) ⊆ A := by
    intro i y hy
    rw [hUnion]
    exact Set.mem_iUnion.mpr ⟨i, hy⟩
  -- The glued map, defined using a chosen local chart at each point.
  set f : K.space → A := fun x =>
    ⟨(d.chart (idx x) (xi x)).val,
      hclosure_sub _ (d.chart (idx x) (xi x)).property⟩ with hf_def
  have hagree : ∀ (i : ι) (x : K.space) (xi_i : (d.K i).space),
      xi_i.val = x.val → (f x).val = (d.chart i xi_i).val := by
    intro i x xi_i hxi_i
    have hmatch : (d.chart (idx x) (xi x)).val = (d.chart i xi_i).val := by
      apply (d.matching (idx x) i (xi x) xi_i).mpr
      rw [hxi x, hxi_i]
    show (d.chart (idx x) (xi x)).val = (d.chart i xi_i).val
    exact hmatch
  have hf_cont : Continuous f := by
    let S : ι → Set K.space := fun i => Subtype.val ⁻¹' (d.K i).space
    apply LocallyFinite.continuous (locallyFinite_of_finite S)
    · ext x
      constructor
      · intro _
        exact Set.mem_univ x
      · intro _
        apply Set.mem_iUnion.mpr
        refine ⟨idx x, ?_⟩
        show x.val ∈ (d.K (idx x)).space
        rw [← hxi x]
        exact (xi x).property
    · intro i
      show IsClosed (Subtype.val ⁻¹' (d.K i).space)
      exact (hKi_compact i).isClosed.preimage continuous_subtypeVal
    · intro i
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (S i).domRestrict f =
          fun y : S i => (⟨(d.chart i ⟨y.val.val, y.property⟩).val,
            hclosure_sub i (d.chart i ⟨y.val.val, y.property⟩).property⟩ : A) := by
        funext y
        apply Subtype.ext
        show (f y.val).val = (d.chart i ⟨y.val.val, y.property⟩).val
        exact hagree i y.val ⟨y.val.val, y.property⟩ rfl
      rw [hfun]
      have hto : Continuous
          (fun y : S i => (⟨y.val.val, y.property⟩ : (d.K i).space)) :=
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
          fun y => y.property
      have hchartval : Continuous
          (fun y : S i => (d.chart i ⟨y.val.val, y.property⟩).val) :=
        continuous_subtypeVal.comp ((d.chart i).continuous.comp hto)
      exact hchartval.subtype_mk fun y =>
        hclosure_sub i (d.chart i ⟨y.val.val, y.property⟩).property
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hval : (f x).val = (f y).val := congrArg Subtype.val hxy
      rw [hagree (idx x) x (xi x) (hxi x), hagree (idx y) y (xi y) (hxi y)] at hval
      have hcoord : (xi x).val = (xi y).val :=
        (d.matching (idx x) (idx y) (xi x) (xi y)).mp hval
      apply Subtype.ext
      exact (hxi x).symm.trans (hcoord.trans (hxi y))
    · intro a
      have ha : a.val ∈ ⋃ i, closure (Pieces i) := by
        rw [← hUnion]
        exact a.property
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      let yi : closure (Pieces i) := ⟨a.val, hi⟩
      let xi_a := (d.chart i).symm yi
      have hchart : (d.chart i xi_a).val = a.val :=
        congrArg Subtype.val ((d.chart i).apply_symm_apply yi)
      let x : K.space := ⟨xi_a.val, (hKmem _).mpr ⟨i, xi_a.property⟩⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      show (f x).val = a.val
      rw [hagree i x xi_a rfl]
      exact hchart
  have hKcompact : IsCompact K.space := by
    rw [hKspace]
    exact isCompact_iUnion hKi_compact
  haveI : CompactSpace K.space := isCompact_iff_compactSpace.mp hKcompact
  let eEquiv : K.space ≃ A := Equiv.ofBijective f hf_bij
  let e : K.space ≃ₜ A :=
    Continuous.homeoOfEquivCompactToT2 (f := eEquiv) hf_cont
  have he : ∀ x : K.space, (e x).val = (f x).val := fun x => rfl
  have hagree_e : ∀ (i : ι) (x : K.space) (xi_i : (d.K i).space),
      xi_i.val = x.val → (e x).val = (d.chart i xi_i).val := by
    intro i x xi_i hxi_i
    rw [he x]
    exact hagree i x xi_i hxi_i
  refine ⟨d.N, K, ?_, e, ?_, ?_⟩
  · show (⋃ i, (d.K i).faces).Finite
    exact Set.finite_iUnion fun i => d.finite i
  · -- The glued graph is the finite union of the local graphs.
    have hgraph_eq :
        (WithLp.toLp 2 ⁻¹' Set.range fun x : K.space =>
          WithLp.toLp 2 (Fin.append (fun r => x.val r) (fun j => (e x).val j))) =
        ⋃ i, (WithLp.toLp 2 ⁻¹' Set.range fun x : (d.K i).space =>
          WithLp.toLp 2 (Fin.append (fun r => x.val r) (fun j => (d.chart i x).val j))) := by
      ext p
      constructor
      · intro hp
        obtain ⟨x, hx⟩ := hp
        apply Set.mem_iUnion.mpr
        refine ⟨idx x, xi x, ?_⟩
        have happ : Fin.append (fun r => (xi x).val r)
            (fun j => (d.chart (idx x) (xi x)).val j) =
            Fin.append (fun r => x.val r) (fun j => (e x).val j) := by
          rw [hagree_e (idx x) x (xi x) (hxi x), hxi x]
        show WithLp.toLp 2 (Fin.append (fun r => (xi x).val r)
          (fun j => (d.chart (idx x) (xi x)).val j)) = WithLp.toLp 2 p
        rw [happ]
        exact hx
      · intro hp
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
        obtain ⟨xi_i, hxi_i⟩ := hi
        let x : K.space := ⟨xi_i.val, (hKmem _).mpr ⟨i, xi_i.property⟩⟩
        refine ⟨x, ?_⟩
        have happ : Fin.append (fun r => x.val r) (fun j => (e x).val j) =
            Fin.append (fun r => xi_i.val r) (fun j => (d.chart i xi_i).val j) := by
          rw [hagree_e i x xi_i rfl]
        show WithLp.toLp 2 (Fin.append (fun r => x.val r)
          (fun j => (e x).val j)) = WithLp.toLp 2 p
        rw [happ]
        exact hxi_i
    show TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' Set.range fun x : K.space =>
      WithLp.toLp 2 (Fin.append (fun r => x.val r) (fun j => (e x).val j)))
    rw [hgraph_eq]
    exact TauCeti.IsSemialgebraic.iUnion fun i => d.semialgebraic i
  · -- Each face lies in one local complex, so the glued image is the local image.
    intro B hB s hs
    have hs' : s ∈ ⋃ i, (d.K i).faces := hs
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs'
    have hlocal := d.adapted i B (Or.inl hB) s hi
    have himage_eq :
        (fun x : K.space => (e x).val) ''
          {x | x.val ∈ intrinsicInterior ℝ
            (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d.N))))} =
        (fun x : (d.K i).space => (d.chart i x).val) ''
          {x | x.val ∈ intrinsicInterior ℝ
            (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d.N))))} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : x.val ∈ (d.K i).space :=
          (d.K i).convexHull_subset_space hi (intrinsicInterior_subset hx)
        refine ⟨⟨x.val, hmem⟩, hx, ?_⟩
        exact (hagree_e i x ⟨x.val, hmem⟩ rfl).symm
      · rintro ⟨xi_i, hx, rfl⟩
        have hmemK : xi_i.val ∈ K.space := (hKmem _).mpr ⟨i, xi_i.property⟩
        refine ⟨⟨xi_i.val, hmemK⟩, hx, ?_⟩
        exact hagree_e i ⟨xi_i.val, hmemK⟩ xi_i rfl
    show (fun x : K.space => (e x).val) ''
        {x | x.val ∈ intrinsicInterior ℝ
          (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d.N))))} ⊆ B ∨
        Disjoint ((fun x : K.space => (e x).val) ''
          {x | x.val ∈ intrinsicInterior ℝ
            (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d.N))))}) B
    rw [himage_eq]
    exact hlocal

end HodgeAtoms
