module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_semialgebraic_triangulation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.semialgebraic_triangulation_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.semialgebraic_boundary_matching_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.semialgebraic_triangulation_stack_lift
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
import TauCeti.Analysis.Convex.OpenSimplex
public section
open CategoryTheory Topology
namespace HodgeAtoms

/-- A compact semialgebraic set and a finite family of semialgebraic sets admit a compatible
finite semialgebraic triangulation. -/
theorem hasCompatibleSemialgebraicTriangulation_of_finite (m : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin m))) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin m))))
    (hS : IsCompact S) (h𝒮 : 𝒮.Finite)
    (hsem : ∀ T ∈ insert S 𝒮, TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' T)) :
    HasCompatibleSemialgebraicTriangulation S 𝒮 := by
  induction m with
  | zero => exact semialgebraic_triangulation_dim_zero S 𝒮
  | succ n ih =>
    obtain ⟨u, 𝒟, k, θ, hstack, hadapted, hP, hsaP⟩ :=
      exists_semialgebraic_boundary_matching_projection S 𝒮 hS h𝒮 hsem
    apply semialgebraic_triangulation_stack_lift S 𝒮 hS u 𝒟 k θ hstack hadapted
    apply ih _ _ hP (hstack.base_cad.finite.image _)
    intro T hT
    rcases Set.mem_insert_iff.mp hT with rfl | ⟨C, hC, rfl⟩
    · exact hsaP
    · have hInj : Function.Injective
          (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
        (PiLp.homeomorph 2 _).symm.injective
      change TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' (WithLp.toLp 2 '' C))
      rw [Set.preimage_image_eq _ hInj]
      exact hstack.base_cad.isSemialgebraic hC

/-- Transport a neighbourhood deformation retraction along a homeomorphism. -/
theorem exists_neighborhoodDeformationRetractionData_image_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {N : Set X}
    (d : NeighborhoodDeformationRetractionData X N) :
    Nonempty (NeighborhoodDeformationRetractionData Y (e '' N)) := by
  classical
  have hmemU : ∀ y : ↥(e '' d.U), e.symm y.val ∈ d.U := by
    intro y
    obtain ⟨u, hu, h⟩ := y.property
    have h2 : e.symm y.val = u := by rw [← h]; simp
    rw [h2]; exact hu
  have hmemN : ∀ y : ↥(e '' N), e.symm y.val ∈ N := by
    intro y
    obtain ⟨u, hu, h⟩ := y.property
    have h2 : e.symm y.val = u := by rw [← h]; simp
    rw [h2]; exact hu
  have hsub : e '' N ⊆ e '' d.U := Set.image_mono d.hNU
  refine ⟨⟨e '' d.U, e.isOpen_image.mpr d.hU_open, hsub,
    ContinuousMap.inclusion hsub, fun x => rfl,
    ⟨fun y => ⟨e ((d.r ⟨e.symm y.val, hmemU y⟩).val),
        Set.mem_image_of_mem e (d.r ⟨e.symm y.val, hmemU y⟩).property⟩,
      (e.continuous.comp (continuous_subtypeVal.comp (d.r.continuous.comp
        ((e.symm.continuous.comp continuous_subtypeVal).subtype_mk _)))).subtype_mk _⟩,
    ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    show e ((d.r ⟨e.symm x.val, hmemU ⟨x.val, hsub x.property⟩⟩).val) = x.val
    have h1 : (⟨e.symm x.val, hmemU ⟨x.val, hsub x.property⟩⟩ : ↥d.U) =
        d.i ⟨e.symm x.val, hmemN x⟩ :=
      Subtype.ext (d.hi_inclusion ⟨e.symm x.val, hmemN x⟩).symm
    rw [h1, d.hr_retract]
    simp
  · refine ⟨⟨⟨fun p => ⟨e ((d.H_rel (p.1, ⟨e.symm p.2.val, hmemU p.2⟩)).val),
        ⟨_, (d.H_rel _).property, rfl⟩⟩, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact Continuous.subtype_mk
        (e.continuous.comp (continuous_subtypeVal.comp
          (d.H_rel.continuous_toFun.comp (continuous_fst.prodMk
            ((e.symm.continuous.comp (continuous_subtypeVal.comp continuous_snd)).subtype_mk _))))) _
    · intro y
      apply Subtype.ext
      show e ((d.H_rel (0, ⟨e.symm y.val, hmemU y⟩)).val) = _
      calc e ((d.H_rel (0, ⟨e.symm y.val, hmemU y⟩)).val)
          = e (((d.i.comp d.r) ⟨e.symm y.val, hmemU y⟩).val) :=
          congrArg (fun w : ↥d.U => e w.val) (d.H_rel.map_zero_left _)
        _ = _ := by simp [ContinuousMap.comp_apply, d.hi_inclusion]
    · intro y
      apply Subtype.ext
      show e ((d.H_rel (1, ⟨e.symm y.val, hmemU y⟩)).val) = y.val
      calc e ((d.H_rel (1, ⟨e.symm y.val, hmemU y⟩)).val)
          = e ((⟨e.symm y.val, hmemU y⟩ : ↥d.U).val) :=
          congrArg (fun w : ↥d.U => e w.val) (d.H_rel.map_one_left _)
        _ = y.val := by simp
    · intro t y hy
      apply Subtype.ext
      show e ((d.H_rel (t, ⟨e.symm y.val, hmemU y⟩)).val) = _
      have hz : (⟨e.symm y.val, hmemU y⟩ : ↥d.U) ∈ {x : ↥d.U | (x : X) ∈ N} :=
        hmemN ⟨y.val, hy⟩
      rw [congrArg Subtype.val (d.H_rel.eq_fst t hz)]
      simp [ContinuousMap.comp_apply, d.hi_inclusion]

/-- A closed semialgebraic subset of a compact semialgebraic set in Euclidean space has a
strong deformation retraction of a neighbourhood inside the ambient set. -/
theorem exists_neighborhoodDeformationRetractionData_of_isSemialgebraic
    {M : ℕ} {A B : Set (EuclideanSpace ℝ (Fin M))} (hA : IsCompact A)
    (hsA : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (hsB : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' B)) (hB : IsClosed B) :
    Nonempty (NeighborhoodDeformationRetractionData ↥A (Subtype.val ⁻¹' B)) := by
  classical
  obtain ⟨Nn, K, hfin, e, hgraph, hcompat⟩ :=
    hasCompatibleSemialgebraicTriangulation_of_finite M A {B} hA (Set.finite_singleton B) (by
      intro T hT
      rcases Set.mem_insert_iff.mp hT with rfl | hTB
      · exact hsA
      · rw [Set.mem_singleton_iff] at hTB
        rw [hTB]
        exact hsB)
  haveI : Finite K.faces := hfin.to_subtype
  have hloc : LocallyFinite (fun s : K.faces =>
      ((Subtype.val : K.space → EuclideanSpace ℝ (Fin Nn)) ⁻¹'
        convexHull ℝ ((s : Finset (EuclideanSpace ℝ (Fin Nn))) : Set _))) :=
    locallyFinite_of_finite _
  set L := K.vertexScheme with hLdef
  set φ := K.realizationHomeomorph hloc with hφdef
  set ψ : AbstractSimplicialComplex.Realization L ≃ₜ ↥A := φ.trans e with hψdef
  have hφval : ∀ z : AbstractSimplicialComplex.Realization L,
      (φ z).val = K.realizationToAmbient z := by
    intro z
    have h := K.realizationToAmbient_realizationHomeomorph_symm_apply hloc (φ z)
    rw [← hφdef, Homeomorph.symm_apply_apply] at h
    exact h.symm
  -- (A) a point whose support is `σ` lies in the open simplex of `σ`.
  have hAchar : ∀ (z : AbstractSimplicialComplex.Realization L) (σ : Finset K.vertices),
      σ ∈ L.faces → z.val.support = σ →
      (φ z).val ∈ intrinsicInterior ℝ (convexHull ℝ
        ((σ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Finset _) : Set _)) := by
    intro z σ hσ hz
    rw [hφval z, ← K.range_vertexScheme_face_coe ⟨σ, hσ⟩]
    have hp := K.affineIndependent_vertexScheme_face ⟨σ, hσ⟩
    apply hp.mem_intrinsicInterior_convexHull_iff.mpr
    refine ⟨fun a => z.val a.1,
      fun a => AbstractSimplicialComplex.Realization.pos_of_mem_support L z (by rw [hz]; exact a.2),
      ?_, ?_⟩
    · calc ∑ a : σ, z.val a.1 = ∑ v ∈ σ, z.val v := Finset.sum_attach σ (fun v => z.val v)
        _ = 1 := AbstractSimplicialComplex.Realization.sum_eq_one_of_support_subset L z (by rw [hz])
    · have hwsum : ∑ a : σ, z.val a.1 = 1 :=
        (Finset.sum_attach σ (fun v => z.val v)).trans
          (AbstractSimplicialComplex.Realization.sum_eq_one_of_support_subset L z (by rw [hz]))
      calc Finset.univ.affineCombination ℝ
            (fun a : σ => ((a : K.vertices) : EuclideanSpace ℝ (Fin Nn))) (fun a => z.val a.1)
          = ∑ a : σ, z.val a.1 • ((a : K.vertices) : EuclideanSpace ℝ (Fin Nn)) :=
          Finset.affineCombination_eq_linear_combination _ _ _ hwsum
        _ = ∑ v ∈ σ, z.val v • (v : EuclideanSpace ℝ (Fin Nn)) :=
          Finset.sum_attach σ (fun v => z.val v • (v : EuclideanSpace ℝ (Fin Nn)))
        _ = K.realizationToAmbient z := by
          rw [K.realizationToAmbient_apply, Finsupp.linearCombination_apply, ← hz]
          rfl
  -- (B) a point of the open simplex of `σ` has support containing `σ`.
  have hBchar : ∀ (z : AbstractSimplicialComplex.Realization L) (σ : Finset K.vertices),
      σ ∈ L.faces →
      (φ z).val ∈ intrinsicInterior ℝ (convexHull ℝ
        ((σ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Finset _) : Set _)) →
      σ ⊆ z.val.support := by
    intro z σ hσ hzmem
    have hτ : z.val.support ∈ L.faces := AbstractSimplicialComplex.support_mem L z
    have hσσ : z.val.support ⊆ σ := by
      have hmem := (K.realizationToAmbient_mem_convexHull_map_iff ⟨σ, hσ⟩ z).mp
      rw [hφval z] at hzmem
      exact hmem (intrinsicInterior_subset hzmem)
    rw [hφval z, ← K.range_vertexScheme_face_coe ⟨σ, hσ⟩] at hzmem
    have hp := K.affineIndependent_vertexScheme_face ⟨σ, hσ⟩
    have hset : (fun a : σ => ((a : K.vertices) : EuclideanSpace ℝ (Fin Nn))) ''
        {a : σ | (a : K.vertices) ∈ z.val.support} =
        ((z.val.support.map (Function.Embedding.subtype (· ∈ K.vertices)) : Finset _) : Set _) := by
      rw [Finset.coe_map]
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a.1, ha, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hσσ hv⟩, hv, rfl⟩
    have hmem : K.realizationToAmbient z ∈ convexHull ℝ
        ((fun a : σ => ((a : K.vertices) : EuclideanSpace ℝ (Fin Nn))) ''
          {a : σ | (a : K.vertices) ∈ z.val.support}) := by
      rw [hset]
      exact (K.realizationToAmbient_mem_convexHull_map_iff ⟨z.val.support, hτ⟩ z).mpr
        (Finset.Subset.refl _)
    have huniv := hp.eq_univ_of_mem_intrinsicInterior_convexHull hzmem hmem
    intro v hv
    have hv2 : (⟨v, hv⟩ : σ) ∈ {a : σ | (a : K.vertices) ∈ z.val.support} := by
      rw [huniv]
      exact Set.mem_univ _
    exact hv2
  -- The subcomplex `P` of faces whose open simplex maps into `B`.
  obtain ⟨P, hPmem⟩ : ∃ P : PreAbstractSimplicialComplex K.vertices, ∀ σ, σ ∈ P ↔
      σ ∈ L.faces ∧ ∀ z : AbstractSimplicialComplex.Realization L, z.val.support = σ →
        (ψ z).val ∈ B := by
    refine ⟨⟨{σ | σ ∈ L.faces ∧
        ∀ z : AbstractSimplicialComplex.Realization L, z.val.support = σ → (ψ z).val ∈ B}, ?_⟩,
      fun σ => Iff.rfl⟩
    rintro σ ⟨hσL, hσP⟩
    refine ⟨(L.isRelLowerSet_faces hσL).1,
      fun τ hτσ hτne => ⟨(L.isRelLowerSet_faces hσL).2 hτσ hτne, ?_⟩⟩
    intro z hzτ
    obtain ⟨v0, hv0⟩ := hτne
    haveI : Nonempty σ := ⟨⟨v0, hτσ hv0⟩⟩
    have hp := K.affineIndependent_vertexScheme_face ⟨σ, hσL⟩
    have hamb_hull : (φ z).val ∈ convexHull ℝ
        ((σ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Finset _) : Set _) := by
      rw [hφval z]
      exact (K.realizationToAmbient_mem_convexHull_map_iff ⟨σ, hσL⟩ z).mpr (by rw [hzτ]; exact hτσ)
    set c := Finset.univ.centroid ℝ (fun a : σ => ((a : K.vertices) : EuclideanSpace ℝ (Fin Nn)))
      with hcdef
    have hc_open : c ∈ intrinsicInterior ℝ (convexHull ℝ
        ((σ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Finset _) : Set _)) := by
      rw [← K.range_vertexScheme_face_coe ⟨σ, hσL⟩]
      exact hp.centroid_mem_intrinsicInterior_convexHull
    have hamb_ic : (φ z).val ∈ intrinsicClosure ℝ (convexHull ℝ
        ((σ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Finset _) : Set _)) :=
      subset_intrinsicClosure hamb_hull
    set u : ℕ → EuclideanSpace ℝ (Fin Nn) :=
      fun n => ((1 / 2 : ℝ) ^ (n + 1)) • c + (1 - (1 / 2 : ℝ) ^ (n + 1)) • (φ z).val with hudef
    have hu_open : ∀ n, u n ∈ intrinsicInterior ℝ (convexHull ℝ
        ((σ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Finset _) : Set _)) := by
      intro n
      have ht0 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
      have ht1 : (1 / 2 : ℝ) ^ (n + 1) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
      apply Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        (convex_convexHull ℝ _) hc_open hamb_ic
      exact ⟨(1 / 2) ^ (n + 1), 1 - (1 / 2) ^ (n + 1), ht0, by linarith, by ring, rfl⟩
    have hu_space : ∀ n, u n ∈ K.space := fun n =>
      K.convexHull_subset_space (K.mem_vertexScheme_iff.mp hσL)
        (intrinsicInterior_subset (hu_open n))
    have hwval : ∀ n, (φ (φ.symm ⟨u n, hu_space n⟩)).val = u n := fun n => by simp
    have hwsupp : ∀ n, (φ.symm ⟨u n, hu_space n⟩).val.support = σ := by
      intro n
      apply Finset.Subset.antisymm
      · exact (K.realizationToAmbient_mem_convexHull_map_iff ⟨σ, hσL⟩ _).mp (by
          rw [← hφval, hwval n]
          exact intrinsicInterior_subset (hu_open n))
      · exact hBchar _ σ hσL (by rw [hwval n]; exact hu_open n)
    have ht : Filter.Tendsto (fun n => (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      simpa [pow_succ] using hpow.mul_const (1 / 2 : ℝ)
    have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (φ z).val) := by
      have heq : ∀ n, u n = (φ z).val + ((1 / 2 : ℝ) ^ (n + 1)) • (c - (φ z).val) := by
        intro n
        show ((1 / 2 : ℝ) ^ (n + 1)) • c + (1 - (1 / 2 : ℝ) ^ (n + 1)) • (φ z).val = _
        module
      rw [funext heq]
      simpa using Filter.Tendsto.add tendsto_const_nhds (ht.smul_const (c - (φ z).val))
    have hw_tendsto : Filter.Tendsto (fun n => φ.symm ⟨u n, hu_space n⟩)
        Filter.atTop (𝓝 z) := by
      have h1 : Filter.Tendsto (fun n => (⟨u n, hu_space n⟩ : K.space))
          Filter.atTop (𝓝 (φ z)) :=
        tendsto_subtype_rng.mpr hu_tendsto
      have h2 := (φ.symm.continuous.tendsto (φ z)).comp h1
      rw [Homeomorph.symm_apply_apply] at h2
      exact Filter.Tendsto.congr (fun n => rfl) h2
    have hψtendsto : Filter.Tendsto (fun n => (ψ (φ.symm ⟨u n, hu_space n⟩)).val)
        Filter.atTop (𝓝 (ψ z).val) :=
      (continuous_subtypeVal.tendsto _).comp ((ψ.continuous.tendsto _).comp hw_tendsto)
    exact hB.mem_of_tendsto hψtendsto
      (Filter.Eventually.of_forall (fun n => hσP _ (hwsupp n)))
  have heq : ψ ⁻¹' (Subtype.val ⁻¹' B) = {y | y.val.support ∈ P} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hy
      rw [hPmem]
      have hσL : y.val.support ∈ L.faces := AbstractSimplicialComplex.support_mem L y
      refine ⟨hσL, fun z hz => ?_⟩
      have hface : ((y.val.support.map (Function.Embedding.subtype (· ∈ K.vertices)) :
          Finset _) : Set _) =
          (K.vertexSchemeFaceEquiv ⟨y.val.support, hσL⟩ :
            Set (EuclideanSpace ℝ (Fin Nn))) := by
        rw [K.vertexSchemeFaceEquiv_apply_coe]
      have hzmem : (φ z).val ∈ intrinsicInterior ℝ (convexHull ℝ
          (K.vertexSchemeFaceEquiv ⟨y.val.support, hσL⟩ :
            Set (EuclideanSpace ℝ (Fin Nn)))) := by
        have h := hAchar z _ hσL hz
        rwa [hface] at h
      have hymem : (φ y).val ∈ intrinsicInterior ℝ (convexHull ℝ
          (K.vertexSchemeFaceEquiv ⟨y.val.support, hσL⟩ :
            Set (EuclideanSpace ℝ (Fin Nn)))) := by
        have h := hAchar y _ hσL rfl
        rwa [hface] at h
      rcases hcompat B (by simp) _ (K.vertexSchemeFaceEquiv ⟨y.val.support, hσL⟩).property with
        hsub | hdisj
      · exact hsub ⟨φ z, hzmem, rfl⟩
      · exact absurd hy (Set.disjoint_left.mp hdisj ⟨φ y, hymem, rfl⟩)
    · intro hy
      rw [hPmem] at hy
      exact hy.2 y rfl
  have hdL : NeighborhoodDeformationRetractionData
      (AbstractSimplicialComplex.Realization L) {y | y.val.support ∈ P} :=
    ⟨L.openSimplicialNeighborhood P, L.isOpen_openSimplicialNeighborhood P,
      L.setOf_support_mem_subset_openSimplicialNeighborhood P,
      ContinuousMap.inclusion (L.setOf_support_mem_subset_openSimplicialNeighborhood P),
      fun x => rfl, L.openSimplicialNeighborhoodRetraction P,
      fun x => L.openSimplicialNeighborhoodRetraction_inclusion P x,
      (L.openSimplicialNeighborhoodDeformation P).symm⟩
  obtain ⟨dA⟩ := exists_neighborhoodDeformationRetractionData_image_homeomorph ψ hdL
  have himg : ψ '' {y | y.val.support ∈ P} = Subtype.val ⁻¹' B := by
    rw [← heq]
    exact ψ.image_preimage _
  rw [himg] at dA
  exact ⟨dA⟩

end HodgeAtoms
