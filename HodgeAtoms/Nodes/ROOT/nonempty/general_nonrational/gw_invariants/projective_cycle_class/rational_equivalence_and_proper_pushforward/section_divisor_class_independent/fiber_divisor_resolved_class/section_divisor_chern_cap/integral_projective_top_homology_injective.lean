module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound
import Mathlib.Algebra.Module.ULift
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Homotopy.LocallyContractible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.homeomorph_locally_contractible
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.point_map_open_embedding
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSmoothModel
import StacksFrontier.AlgebraicGeometry.Variety.Projective.GenericProjection
import StacksFrontier.AlgebraicGeometry.Spaces.InfiniteFibreContractedPiece
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import StacksFrontier.Topology.Dimension.Krull
import TauCeti.AlgebraicTopology.Singular.Basic
import TauCeti.Topology.ContinuousMap.CodRestrict
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_integral_complex_points_connected
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The underlying space of a finite geometric simplicial complex is locally contractible:
a small ball around a point meets only faces containing the point, and segment homotopy to the
point stays inside those faces. -/
private theorem simplicialSpace_locallyContractible {N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (hK : K.faces.Finite) :
        LocallyContractibleSpace K.space := by
  intro x U hU
  set Bad : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋃ s ∈ {s ∈ K.faces | (x : EuclideanSpace ℝ (Fin N)) ∉ convexHull ℝ (s : Set _)},
      convexHull ℝ (s : Set _) with hBad
  have hBadClosed : IsClosed Bad := by
    apply Set.Finite.isClosed_biUnion
    · exact hK.subset (Set.sep_subset _ _)
    · intro s _
      exact (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxBad : (x : EuclideanSpace ℝ (Fin N)) ∈ Badᶜ := by
    simp only [Set.mem_compl_iff, hBad, Set.mem_iUnion, Set.mem_sep_iff, not_exists]
    intro s hs hx
    exact hs.2 hx
  obtain ⟨ε, hεpos, hε⟩ :=
    Metric.mem_nhds_iff.mp (hBadClosed.isOpen_compl.mem_nhds hxBad)
  obtain ⟨ε₂, hε₂pos, hε₂⟩ := Metric.mem_nhds_iff.mp hU
  set δ := min ε ε₂ with hδ
  have hδpos : 0 < δ := lt_min hεpos hε₂pos
  refine ⟨Metric.ball x δ, Metric.ball_subset_ball (min_le_right ε ε₂) |> fun h => h.trans hε₂,
    Metric.ball_mem_nhds x hδpos, ?_⟩
  have hxU : x ∈ U := hε₂ (Metric.mem_ball_self hε₂pos)
  have key : ∀ (t : unitInterval) (v : ↥(Metric.ball x δ)),
      (1 - (t : ℝ)) • (v.1 : EuclideanSpace ℝ (Fin N)) +
        (t : ℝ) • (x : EuclideanSpace ℝ (Fin N)) ∈ K.space ∧
      dist ((1 - (t : ℝ)) • (v.1 : EuclideanSpace ℝ (Fin N)) +
        (t : ℝ) • (x : EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) < δ := by
    intro t v
    have hvball : dist (v.1 : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) < δ :=
      Metric.mem_ball.mp v.2
    obtain ⟨τ, hτfaces, hvτ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp v.1.2
    have hxτ : (x : EuclideanSpace ℝ (Fin N)) ∈ convexHull ℝ (τ : Set _) := by
      by_contra hbad
      have hvBad : (v.1 : EuclideanSpace ℝ (Fin N)) ∈ Bad :=
        Set.mem_biUnion ⟨hτfaces, hbad⟩ hvτ
      have hvballε : (v.1 : EuclideanSpace ℝ (Fin N)) ∈
          Metric.ball (x : EuclideanSpace ℝ (Fin N)) ε :=
        Metric.mem_ball.mpr (lt_of_lt_of_le hvball (min_le_left ε ε₂))
      exact (hε hvballε) hvBad
    have hsegτ : (1 - (t : ℝ)) • (v.1 : EuclideanSpace ℝ (Fin N)) +
        (t : ℝ) • (x : EuclideanSpace ℝ (Fin N)) ∈ convexHull ℝ (τ : Set _) :=
      (convex_convexHull ℝ _).segment_subset hvτ hxτ
        ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩
    refine ⟨K.convexHull_subset_space hτfaces hsegτ, ?_⟩
    have heq : (1 - (t : ℝ)) • (v.1 : EuclideanSpace ℝ (Fin N)) +
        (t : ℝ) • (x : EuclideanSpace ℝ (Fin N)) - (x : EuclideanSpace ℝ (Fin N)) =
        (1 - (t : ℝ)) • ((v.1 : EuclideanSpace ℝ (Fin N)) - (x : EuclideanSpace ℝ (Fin N))) := by
      module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2), ← dist_eq_norm]
    calc (1 - (t : ℝ)) * dist (v.1 : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N))
        ≤ 1 * dist (v.1 : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :=
          mul_le_mul_of_nonneg_right (by linarith [t.2.1]) dist_nonneg
      _ < δ := by simpa using hvball
  have ht : Continuous fun p : unitInterval × ↥(Metric.ball x δ) => (p.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have hv : Continuous fun p : unitInterval × ↥(Metric.ball x δ) =>
      (p.2.1 : EuclideanSpace ℝ (Fin N)) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  have hcont : Continuous fun p : unitInterval × ↥(Metric.ball x δ) =>
      (⟨⟨(1 - (p.1 : ℝ)) • (p.2.1 : EuclideanSpace ℝ (Fin N)) +
        (p.1 : ℝ) • (x : EuclideanSpace ℝ (Fin N)), (key p.1 p.2).1⟩,
      hε₂ (Metric.mem_ball.mpr (by rw [Subtype.dist_eq]; exact lt_of_lt_of_le (key p.1 p.2).2 (min_le_right ε ε₂)))⟩ : ↥U) := by
    have hsegcont : Continuous fun p : unitInterval × ↥(Metric.ball x δ) =>
        (1 - (p.1 : ℝ)) • (p.2.1 : EuclideanSpace ℝ (Fin N)) +
          (p.1 : ℝ) • (x : EuclideanSpace ℝ (Fin N)) :=
      ((continuous_const.sub ht).smul hv).add (ht.smul continuous_const)
    exact (hsegcont.subtype_mk (fun p => (key p.1 p.2).1)).subtype_mk
      (fun p => hε₂ (Metric.mem_ball.mpr (by
        rw [Subtype.dist_eq]
        exact lt_of_lt_of_le (key p.1 p.2).2 (min_le_right ε ε₂))))
  refine ⟨⟨x, hxU⟩, Nonempty.intro (ContinuousMap.Homotopy.mk ⟨_, hcont⟩ ?_ ?_)⟩
  · intro v
    apply Subtype.ext
    apply Subtype.ext
    simp
  · intro v
    apply Subtype.ext
    apply Subtype.ext
    simp

/-- The complex points of a reduced projective complex scheme are locally contractible,
transported from a finite triangulation. -/
@[blueprint "HodgeAtoms.locallyContractibleSpace_projective_complexPoint"]
theorem locallyContractibleSpace_projective_complexPoint
    (W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsReduced W.left]
    [IsProjective W.hom] (d : ℕ) (hd : topologicalKrullDim W.left = d) :
    LocallyContractibleSpace (ComplexPoint W) := by
  obtain ⟨N, K, hK, -, ⟨e⟩⟩ := finiteTriangulation W d hd
  exact Homeomorph.locallyContractibleSpace e (simplicialSpace_locallyContractible K hK)


/-- Rational singular homology above twice the dimension of a reduced projective complex
scheme vanishes, with coefficients `ModuleCat.of ℚ ℚ` in Tau Ceti's singular homology
functor. Transferred from `projectiveHomologyBound` (ULift ℚ coefficients) along
`ULift.moduleEquiv`. -/
private theorem projectiveHomologyBoundRationalModuleCat
    (W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsReduced W.left]
    [IsProjective W.hom]
    (d : ℕ) (hd : topologicalKrullDim W.left = d) (n : ℕ) (hn : 2 * d < n) :
    CategoryTheory.Limits.IsZero ((((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of (ComplexPoint W)))) := by
  have h := projectiveHomologyBound W d hd n hn
  let e : ModuleCat.of ℚ (ULift.{0} ℚ) ≅ ModuleCat.of ℚ ℚ :=
    LinearEquiv.toModuleIso (ULift.moduleEquiv (R := ℚ) (M := ℚ))
  exact h.of_iso (HomologicalComplex.homologyMapIso
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).mapIso e).app
      (TopCat.of (ComplexPoint W))) n).symm

/-- If the inclusion of `A` in `X` is homotopic to a map factoring through a subspace `D`
whose degree-`n` rational singular homology vanishes, then the projection
`Hₙ(X; ℚ) → Hₙ(X, A; ℚ)` (Tau Ceti's relative singular homology) is injective. -/
private theorem singularHomologyProjection_injective_of_factor_homotopy
    {X : Type} [TopologicalSpace X] {D A : Set X} (n : ℕ)
    (hD : CategoryTheory.Limits.IsZero
      (((TauCeti.singularChains ℚ).obj (TopCat.of D)).homology n))
    (F : C(A, D))
    (hhom : (⟨Subtype.val, continuous_subtypeVal⟩ : C(A, X)).Homotopic
      ((⟨Subtype.val, continuous_subtypeVal⟩ : C(D, X)).comp F)) :
    Function.Injective ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyπ
      (ModuleCat.of ℚ ℚ) n) := by
  intro α β hab
  have hδ : (TopPair.ofSubset (X := TopCat.of X) A).singularHomologyπ
      (ModuleCat.of ℚ ℚ) n (α - β) = 0 := by
    rw [map_sub, hab, sub_self]
  have hex := (TopPair.ofSubset (X := TopCat.of X) A).singularHomology_exact_space
    (ModuleCat.of ℚ ℚ) n
  obtain ⟨ε, hε⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp hex (α - β) hδ
  have hε0 : (SSet.homologyMap (TopCat.toSSet.map
      (TopPair.ofSubset (X := TopCat.of X) A).map) (ModuleCat.of ℚ ℚ) n) ε = 0 := by
    have h1 : (SSet.homologyMap (TopCat.toSSet.map
        (TopPair.ofSubset (X := TopCat.of X) A).map) (ModuleCat.of ℚ ℚ) n) ε =
        ContinuousMap.singularHomologyMap ℚ n
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(A, X)) ε := by
      rw [ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map]
      rfl
    have hy : ContinuousMap.singularHomologyMap ℚ n F ε = 0 :=
      @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hD) _ _
    rw [h1, ContinuousMap.singularHomologyMap_eq_of_homotopic ℚ n hhom,
      ContinuousMap.singularHomologyMap_comp
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(D, X)) F ε, hy, map_zero]
    rfl
  exact sub_eq_zero.mp (hε.symm.trans hε0)

/-- The complement of the image of an open immersion `a : Z ⟶ V` into an integral projective
complex scheme is modeled by a reduced projective closed subscheme `W` (the reduced complement
of `a`), of Krull dimension `⊥` or some `d < k`; the complex points of `W` embed onto the
complement of the range of `a` on complex points. -/
private theorem exists_complementScheme {k : ℕ} {V Z : Over (Spec ↧ℂ)}
    [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
    (hDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (a : Z ⟶ V) [IsOpenImmersion a.left] (z : ComplexPoint Z) :
    ∃ (W : Over (Spec ↧ℂ)) (i : W ⟶ V), AlgebraicGeometry.IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsProjective W.hom ∧ AlgebraicGeometry.IsReduced W.left ∧
      (topologicalKrullDim W.left = ⊥ ∨
        ∃ d : ℕ, d < k ∧ topologicalKrullDim W.left = (d : WithBot ℕ∞)) ∧
      Topology.IsEmbedding (Point.map i) ∧
      Set.range (Point.map i) = (Set.range (Point.map a))ᶜ := by
  classical
  set ι := Stacks.EtaleCohomology.openImmersionReducedComplementι a.left with hιdef
  haveI : AlgebraicGeometry.IsClosedImmersion ι := inferInstance
  have hnotiso : ¬ IsIso ι := by
    intro hiso
    haveI := hiso
    have hsurj : Function.Surjective ⇑ι.base := by
      intro y
      refine ⟨(asIso ι).inv.base y, ?_⟩
      have he := (asIso ι).inv_hom_id
      rw [CategoryTheory.asIso_hom] at he
      have h1 : ((asIso ι).inv ≫ ι).base y = y := by
        rw [he]
        rfl
      rw [Scheme.Hom.comp_base] at h1
      exact h1
    have hrange : Set.range a.left.base = ∅ := by
      have h1 := Stacks.EtaleCohomology.range_openImmersionReducedComplementι (o := a.left)
      rw [hsurj.range_eq] at h1
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact (h1 ▸ Set.mem_univ x) hx
    have hmem : a.left.base z.underlying ∈ Set.range a.left.base := ⟨z.underlying, rfl⟩
    rw [hrange] at hmem
    exact hmem
  have hdimlt : topologicalKrullDim (Over.mk (ι ≫ V.hom)).left < (k : WithBot ℕ∞) := by
    haveI : TopologicalSpace.NoetherianSpace V.left :=
      Stacks.AlgebraicGeometry.noetherianSpace_of_isProper_over_field V.hom
    have hlt := Stacks.AlgebraicGeometry.IsClosedImmersion.topologicalKrullDim_lt ι hnotiso
      (by
        rw [hDim]
        intro h
        have h' : ((k : ℕ∞) : WithBot ℕ∞) = ⊤ := h
        rw [WithBot.coe_eq_top] at h'
        exact (ENat.natCast_ne_top k) h')
    rwa [hDim] at hlt
  haveI : AlgebraicGeometry.IsClosedImmersion ((Over.homMk ι rfl : (Over.mk (ι ≫ V.hom)) ⟶ V).left) :=
    (inferInstance : AlgebraicGeometry.IsClosedImmersion ι)
  refine ⟨Over.mk (ι ≫ V.hom), Over.homMk ι rfl,
    (inferInstance : AlgebraicGeometry.IsClosedImmersion ι),
    HodgeAtoms.closedSubscheme_isProjective ℂ V.hom ι,
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _, ?_,
    ComplexPoint.isEmbedding_map_of_closedImmersion _, ?_⟩
  · have hcases : topologicalKrullDim (Over.mk (ι ≫ V.hom)).left = ⊥ ∨
        ∃ d : ℕ, topologicalKrullDim (Over.mk (ι ≫ V.hom)).left = (d : WithBot ℕ∞) := by
      cases h : topologicalKrullDim (Over.mk (ι ≫ V.hom)).left using WithBot.recBotCoe with
      | bot => exact Or.inl rfl
      | coe x =>
        cases x using WithTop.recTopCoe with
        | top =>
          exfalso
          rw [h] at hdimlt
          exact (not_lt.mpr le_top) hdimlt
        | coe d =>
          exact Or.inr ⟨d, rfl⟩
    rcases hcases with hbot | ⟨d, hd⟩
    · exact Or.inl hbot
    · refine Or.inr ⟨d, ?_, hd⟩
      rw [hd] at hdimlt
      have h1 : ((d : ℕ∞) : WithBot ℕ∞) < ((k : ℕ∞) : WithBot ℕ∞) := hdimlt
      rw [WithBot.coe_lt_coe] at h1
      exact_mod_cast h1
  · have hrangea := (pointMap_isOpenEmbedding_and_range a).2
    rw [ComplexPoint.range_map_of_closedImmersion, hrangea]
    ext y
    show (y.underlying ∈ Set.range ⇑ι) ↔ y ∉ Point.overOpen a.left.opensRange
    rw [Stacks.EtaleCohomology.range_openImmersionReducedComplementι]
    simp [Point.overOpen]

/-- The reduced complement scheme of `exists_complementScheme` has complex points
homeomorphic to the complement of the range of `a` on complex points, and its rational singular
homology in degree `2k` vanishes: the complement has dimension `< k` (or is empty), so degree
`2k` exceeds twice its dimension. -/
private theorem exists_complement_vanishing {k : ℕ} {V Z : Over (Spec ↧ℂ)}
    [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
    (hDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (a : Z ⟶ V) [IsOpenImmersion a.left] (z : ComplexPoint Z) :
    ∃ (W : Over (Spec ↧ℂ)) (i : W ⟶ V), AlgebraicGeometry.IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsProjective W.hom ∧ AlgebraicGeometry.IsReduced W.left ∧
      (topologicalKrullDim W.left = ⊥ ∨
        ∃ d : ℕ, d < k ∧ topologicalKrullDim W.left = (d : WithBot ℕ∞)) ∧
      Nonempty (ComplexPoint W ≃ₜ ↥((Set.range (Point.map a))ᶜ)) ∧
      CategoryTheory.Limits.IsZero (((TauCeti.singularChains ℚ).obj
        (TopCat.of (↥((Set.range (Point.map a))ᶜ)))).homology (2 * k)) := by
  obtain ⟨W, i, hclosed, hproj, hred, hdim, hemb, hrange⟩ :=
    exists_complementScheme hDim a z
  have hpre : (Point.map i) ⁻¹' Set.range (Point.map i) = Set.univ := by
    ext x
    simp
  have e1 := hemb.homeomorphOfSubsetRange (s := Set.range (Point.map i)) (Set.Subset.refl _)
  rw [hpre] at e1
  have e : ComplexPoint W ≃ₜ ↥((Set.range (Point.map a))ᶜ) :=
    ((Homeomorph.Set.univ (ComplexPoint W)).symm.trans e1).trans (Homeomorph.setCongr hrange)
  refine ⟨W, i, hclosed, hproj, hred, hdim, ⟨e⟩, ?_⟩
  rcases hdim with hbot | ⟨d, hdlt, hd⟩
  · haveI : IsEmpty (ComplexPoint W) :=
      ⟨fun w => ((Stacks.topologicalKrullDim_eq_bot_iff_isEmpty _).mp hbot).false w.underlying⟩
    haveI : IsEmpty ↥((Set.range (Point.map a))ᶜ) := ⟨fun y => IsEmpty.false (e.symm y)⟩
    exact TauCeti.isZero_singularHomology_of_isEmpty (C := ModuleCat.{0} ℚ)
      (R := ModuleCat.of ℚ ℚ) (X := TopCat.of (↥((Set.range (Point.map a))ᶜ))) (n := 2 * k)
  · haveI := hred
    haveI := hproj
    have hb := projectiveHomologyBoundRationalModuleCat W d hd (2 * k) (by omega)
    rw [TauCeti.singularHomologyFunctor_obj_obj] at hb
    exact hb.of_iso (HomologicalComplex.homologyMapIso
      ((TauCeti.singularChains ℚ).mapIso (TopCat.isoOfHomeo e)) (2 * k)).symm

/-- There is an open neighbourhood `A` of the complement `D` of the range of `a` on complex
points such that the inclusion of `A` into `V(C)` is homotopic to a map factoring through `D`:
embed `V(C)` in Euclidean space by a finite semialgebraic model, retract neighbourhoods of the
embedded `V(C)` and of the embedded `D` from local contractibility, and join points near `D` to
their retractions by segments staying in the larger retract neighbourhood. -/
private theorem exists_open_homotopyThroughComplement {k : ℕ} {V Z : Over (Spec ↧ℂ)}
    [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
    (hDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (a : Z ⟶ V) [IsOpenImmersion a.left] (z : ComplexPoint Z) :
    ∃ A : Set (ComplexPoint V), IsOpen A ∧ (Set.range (Point.map a))ᶜ ⊆ A ∧
      ∃ F : C(↥A, ↥((Set.range (Point.map a))ᶜ)),
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥A, ComplexPoint V)).Homotopic
          ((⟨Subtype.val, continuous_subtypeVal⟩ :
            C(↥((Set.range (Point.map a))ᶜ), ComplexPoint V)).comp F) := by
  classical
  obtain ⟨W, i, _hclosed, hproj, hred, hdim, ⟨eW⟩, _hvan⟩ :=
    exists_complement_vanishing hDim a z
  haveI := hred
  haveI := hproj
  set D : Set (ComplexPoint V) := (Set.range (Point.map a))ᶜ with hDdef
  have hDclosed : IsClosed D := by
    rw [hDdef, (pointMap_isOpenEmbedding_and_range a).2]
    exact (Point.isOpen_overOpen _).isClosed_compl
  haveI : CompactSpace (ComplexPoint V) := AlgebraicGeometry.IsProjective.complexPoint_compactSpace
  obtain ⟨M, Aeucl, hAcompact, _, _, ⟨eV⟩⟩ := exists_compact_semialgebraic_model V k hDim
  have hLCV : LocallyContractibleSpace (ComplexPoint V) := by
    haveI : AlgebraicGeometry.IsReduced V.left := inferInstance
    exact locallyContractibleSpace_projective_complexPoint V k hDim
  have hLCA : LocallyContractibleSpace Aeucl := Homeomorph.locallyContractibleSpace eV hLCV
  have hLCD : LocallyContractibleSpace D := by
    rcases hdim with hbot | ⟨d, -, hd⟩
    · haveI : IsEmpty (ComplexPoint W) :=
        ⟨fun w => ((Stacks.topologicalKrullDim_eq_bot_iff_isEmpty _).mp hbot).false w.underlying⟩
      haveI : IsEmpty D := ⟨fun y => IsEmpty.false (eW.symm y)⟩
      intro x
      exact (IsEmpty.false x).elim
    · exact Homeomorph.locallyContractibleSpace eW
        (locallyContractibleSpace_projective_complexPoint W d hd)
  set f : ComplexPoint V → EuclideanSpace ℝ (Fin M) := fun y => (eV y : EuclideanSpace ℝ (Fin M)) with hfdef
  have hfemb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp eV.isEmbedding.isEmbedding
  set Deucl : Set (EuclideanSpace ℝ (Fin M)) := f '' D with hDeudef
  have hDeuclA : Deucl ⊆ Aeucl := by
    rintro _ ⟨w, -, rfl⟩
    exact (eV w).2
  have hDeuclcompact : IsCompact Deucl :=
    (hDclosed.isCompact).image (hfemb.continuous)
  have hLCDeucl : LocallyContractibleSpace Deucl :=
    Homeomorph.locallyContractibleSpace (hfemb.homeomorphImage D) hLCD
  obtain ⟨UX, hUXopen, hAX, qX, hqXcont, hqXfix⟩ :=
    compact_locallyContractible_neighborhoodRetract M Aeucl hAcompact hLCA
  obtain ⟨UD, hUDopen, hDUD, qD, hqDcont, hqDfix⟩ :=
    compact_locallyContractible_neighborhoodRetract M Deucl hDeuclcompact hLCDeucl
  obtain ⟨δ0, hδ0pos, hδ0sub⟩ :=
    hDeuclcompact.exists_thickening_subset_open hUXopen (fun y hy => hAX (hDeuclA hy))
  set δ := δ0 / 4 with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; linarith
  have hex : ∀ x : ↥Deucl, ∃ ε > 0, ε ≤ δ ∧ ∀ y : ↥UD,
      dist (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) < ε →
      dist ((qD y : ↥Deucl) : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin M)) < 2 * δ := by
    intro x
    have hcont : Continuous fun y : ↥UD => ((qD y : ↥Deucl) : EuclideanSpace ℝ (Fin M)) :=
      continuous_subtypeVal.comp hqDcont
    have hxUD : (x : EuclideanSpace ℝ (Fin M)) ∈ UD := hDUD x.2
    obtain ⟨ε, hεpos, hε⟩ := Metric.continuousAt_iff.mp
      (hcont.continuousAt (x := ⟨(x : EuclideanSpace ℝ (Fin M)), hxUD⟩)) δ hδpos
    refine ⟨min ε δ, lt_min hεpos hδpos, min_le_right ε δ, ?_⟩
    intro y hy
    have hdist : dist y ⟨(x : EuclideanSpace ℝ (Fin M)), hxUD⟩ < ε := by
      rw [Subtype.dist_eq]
      exact lt_of_lt_of_le hy (min_le_left ε δ)
    have h2 := hε hdist
    have hfix : qD ⟨(x : EuclideanSpace ℝ (Fin M)), hxUD⟩ = x := by
      have h3 := hqDfix x
      rwa [show (⟨(x : EuclideanSpace ℝ (Fin M)), hxUD⟩ : ↥UD) =
        ⟨(x : EuclideanSpace ℝ (Fin M)), hDUD x.2⟩ from Subtype.ext rfl]
    rw [hfix] at h2
    have hxy : dist (x : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin M)) ≤ δ := by
      rw [dist_comm]
      exact le_trans hy.le (min_le_right ε δ)
    linarith [dist_triangle ((qD y : ↥Deucl) : EuclideanSpace ℝ (Fin M))
      (x : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin M))]
  choose εx hεxpos hεxle hεx using hex
  obtain ⟨ι, hιcover⟩ := hDeuclcompact.elim_finite_subcover
    (fun x : ↥Deucl => Metric.ball (x : EuclideanSpace ℝ (Fin M)) (εx x))
    (fun _ => Metric.isOpen_ball)
    (fun y hy => Set.mem_iUnion_of_mem ⟨y, hy⟩ (Metric.mem_ball_self (hεxpos ⟨y, hy⟩)))
  set AU : Set (EuclideanSpace ℝ (Fin M)) :=
    UD ∩ ⋃ x ∈ ι, Metric.ball (x : EuclideanSpace ℝ (Fin M)) (εx x) with hAUdef
  have hAUopen : IsOpen AU :=
    hUDopen.inter (isOpen_biUnion fun x _ => Metric.isOpen_ball)
  have hDeuclAU : Deucl ⊆ AU := fun y hy => ⟨hDUD hy, hιcover hy⟩
  have hAUUD : AU ⊆ UD := Set.inter_subset_left
  have hseg : ∀ (y : EuclideanSpace ℝ (Fin M)) (hy : y ∈ AU) (t : unitInterval),
      (1 - (t : ℝ)) • y + (t : ℝ) • ((qD ⟨y, hAUUD hy⟩ : ↥Deucl) :
        EuclideanSpace ℝ (Fin M)) ∈ UX := by
    intro y hy t
    obtain ⟨x, hxι, hxy⟩ := Set.mem_iUnion₂.mp hy.2
    have hdist_yx : dist y (x : EuclideanSpace ℝ (Fin M)) < δ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hxy) (hεxle x)
    have hdist_qy : dist ((qD ⟨y, hAUUD hy⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) y < 2 * δ :=
      hεx x ⟨y, hAUUD hy⟩ (Metric.mem_ball.mp hxy)
    have hdist_qyx : dist ((qD ⟨y, hAUUD hy⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M))
        (x : EuclideanSpace ℝ (Fin M)) ≤
        dist ((qD ⟨y, hAUUD hy⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) y +
          dist y (x : EuclideanSpace ℝ (Fin M)) :=
      dist_triangle _ _ _
    have hmem : (1 - (t : ℝ)) • y + (t : ℝ) • ((qD ⟨y, hAUUD hy⟩ : ↥Deucl) :
        EuclideanSpace ℝ (Fin M)) ∈ Metric.thickening δ0 Deucl := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(x : EuclideanSpace ℝ (Fin M)), x.2, ?_⟩
      have heq : (1 - (t : ℝ)) • y + (t : ℝ) • ((qD ⟨y, hAUUD hy⟩ : ↥Deucl) :
          EuclideanSpace ℝ (Fin M)) - (x : EuclideanSpace ℝ (Fin M)) =
          (1 - (t : ℝ)) • (y - (x : EuclideanSpace ℝ (Fin M))) +
            (t : ℝ) • (((qD ⟨y, hAUUD hy⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) -
              (x : EuclideanSpace ℝ (Fin M))) := by
        module
      rw [dist_eq_norm, heq]
      calc ‖(1 - (t : ℝ)) • (y - (x : EuclideanSpace ℝ (Fin M))) +
            (t : ℝ) • (((qD ⟨y, hAUUD hy⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) -
              (x : EuclideanSpace ℝ (Fin M)))‖
          ≤ ‖(1 - (t : ℝ)) • (y - (x : EuclideanSpace ℝ (Fin M)))‖ +
            ‖(t : ℝ) • (((qD ⟨y, hAUUD hy⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) -
              (x : EuclideanSpace ℝ (Fin M)))‖ :=
            norm_add_le _ _
        _ = (1 - (t : ℝ)) * ‖y - (x : EuclideanSpace ℝ (Fin M))‖ +
            (t : ℝ) * ‖((qD ⟨y, hAUUD hy⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) -
              (x : EuclideanSpace ℝ (Fin M))‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1]
        _ ≤ (1 - (t : ℝ)) * δ + (t : ℝ) * (3 * δ) := by
            have h1 : ‖y - (x : EuclideanSpace ℝ (Fin M))‖ ≤ δ := by
              rw [← dist_eq_norm]
              exact hdist_yx.le
            have h2 : ‖((qD ⟨y, hAUUD hy⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) -
                (x : EuclideanSpace ℝ (Fin M))‖ ≤ 3 * δ := by
              rw [← dist_eq_norm]
              linarith [hdist_qyx, hdist_qy.le, hdist_yx.le]
            exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr t.2.2))
              (mul_le_mul_of_nonneg_left h2 t.2.1)
        _ ≤ 3 * δ := by
            have h3 : (t : ℝ) * δ ≤ δ := by
              rw [mul_comm]
              exact mul_le_of_le_one_right hδpos.le t.2.2
            linarith
        _ < δ0 := by
            rw [hδdef]
            linarith
    exact hδ0sub hmem
  set A : Set (ComplexPoint V) := f ⁻¹' AU with hAdef
  have hAopen : IsOpen A := hAUopen.preimage hfemb.continuous
  have hDA : D ⊆ A := fun y hy => hDeuclAU ⟨y, hy, rfl⟩
  set φ1 : C(↥A, ↥UD) := ⟨fun y => ⟨f y.1, hAUUD y.2⟩,
    Continuous.subtype_mk (hfemb.continuous.comp continuous_subtypeVal) _⟩ with hφ1def
  set qDmap : C(↥UD, ↥Deucl) := ⟨qD, hqDcont⟩ with hqDmapdef
  set ψ : C(↥Deucl, ↥Aeucl) := ⟨fun z => ⟨(z : EuclideanSpace ℝ (Fin M)), hDeuclA z.2⟩,
    Continuous.subtype_mk continuous_subtypeVal _⟩ with hψdef
  set F0 : C(↥A, ComplexPoint V) :=
    (⟨eV.symm, eV.symm.continuous⟩ : C(↥Aeucl, ComplexPoint V)).comp
      (ψ.comp (qDmap.comp φ1)) with hF0def
  have hFmem : ∀ y : ↥A, F0 y ∈ D := by
    intro y
    obtain ⟨w, hw, hw2⟩ := (qD ⟨f y.1, hAUUD y.2⟩).2
    have heq : F0 y = w := by
      apply eV.injective
      apply Subtype.ext
      have h1 : ((eV (F0 y) : ↥Aeucl) : EuclideanSpace ℝ (Fin M)) =
          ((qD ⟨f y.1, hAUUD y.2⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) := by
        simp [hF0def, hψdef, hqDmapdef, hφ1def]
      have h2 : ((eV w : ↥Aeucl) : EuclideanSpace ℝ (Fin M)) = f w := rfl
      rw [h1, h2, hw2]
    rw [heq]
    exact hw
  set F : C(↥A, ↥D) := F0.codRestrict D hFmem with hFdef
  have hsegcont : Continuous fun p : unitInterval × ↥A =>
      (1 - (p.1 : ℝ)) • f p.2.1 +
        (p.1 : ℝ) • ((qD ⟨f p.2.1, hAUUD p.2.2⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) := by
    have ht : Continuous fun p : unitInterval × ↥A => (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have hev : Continuous fun p : unitInterval × ↥A => f p.2.1 :=
      hfemb.continuous.comp (continuous_subtypeVal.comp continuous_snd)
    have hq : Continuous fun p : unitInterval × ↥A =>
        ((qD ⟨f p.2.1, hAUUD p.2.2⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)) :=
      continuous_subtypeVal.comp (hqDcont.comp (Continuous.subtype_mk hev _))
    exact ((continuous_const.sub ht).smul hev).add (ht.smul hq)
  set segMap : C(unitInterval × ↥A, ↥UX) :=
    (⟨fun p => (1 - (p.1 : ℝ)) • f p.2.1 +
      (p.1 : ℝ) • ((qD ⟨f p.2.1, hAUUD p.2.2⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)),
      hsegcont⟩ : C(unitInterval × ↥A, EuclideanSpace ℝ (Fin M))).codRestrict UX
        (fun p => hseg (f p.2.1) p.2.2 p.1) with hsegMapdef
  set H0 : C(unitInterval × ↥A, ComplexPoint V) :=
    (⟨eV.symm, eV.symm.continuous⟩ : C(↥Aeucl, ComplexPoint V)).comp
      ((⟨qX, hqXcont⟩ : C(↥UX, ↥Aeucl)).comp segMap) with hH0def
  refine ⟨A, hAopen, hDA, F, ⟨ContinuousMap.Homotopy.mk H0 ?_ ?_⟩⟩
  · intro y
    have hseg0 : segMap (0, y) = ⟨f y.1, hAX (eV y.1).2⟩ := by
      apply Subtype.ext
      simp only [hsegMapdef, ContinuousMap.coe_codRestrict_apply, ContinuousMap.coe_mk]
      simp
    show H0 (0, y) = y.1
    rw [hH0def]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hseg0]
    exact (congrArg eV.symm (hqXfix (eV y.1))).trans (Homeomorph.symm_apply_apply eV y.1)
  · intro y
    have hseg1 : segMap (1, y) =
        ⟨((qD ⟨f y.1, hAUUD y.2⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)),
          hAX (hDeuclA (qD ⟨f y.1, hAUUD y.2⟩).2)⟩ := by
      apply Subtype.ext
      simp only [hsegMapdef, ContinuousMap.coe_codRestrict_apply, ContinuousMap.coe_mk]
      simp
    show H0 (1, y) = ((⟨Subtype.val, continuous_subtypeVal⟩ :
      C(↥D, ComplexPoint V)).comp F) y
    rw [hH0def]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hseg1]
    have hfix := congrArg eV.symm (hqXfix
      ⟨((qD ⟨f y.1, hAUUD y.2⟩ : ↥Deucl) : EuclideanSpace ℝ (Fin M)),
        hDeuclA (qD ⟨f y.1, hAUUD y.2⟩).2⟩)
    simp only [hFdef, ContinuousMap.coe_codRestrict_apply, hF0def, hψdef, hqDmapdef, hφ1def,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact hfix


/-- Vanishing of the image of a class in local homology at one point of the smooth locus
propagates to every point of the (connected) smooth locus: the equality locus is clopen, by
constancy of local homology on compact chart neighbourhoods transferred along the open
embedding. -/
private theorem singularHomologyπ_compl_singleton_eq_zero_of_point {k : ℕ} {V Z : Over (Spec ↧ℂ)}
    [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
    [SmoothOfRelativeDimension k Z.hom] (a : Z ⟶ V) [IsOpenImmersion a.left]
    (hι : Topology.IsOpenEmbedding (Point.map a)) (z : ComplexPoint Z)
    (δ : ↥((TopCat.toSSet.obj (TopCat.of (ComplexPoint V))).homology (ModuleCat.of ℚ ℚ) (2 * k)))
    (hδ0 : ((TopPair.ofSubset ({Point.map a z}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
      (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0) :
    ∀ y : ComplexPoint Z,
      ((TopPair.ofSubset ({Point.map a y}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
        (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0 := by
  classical
  haveI : T2Space (ComplexPoint Z) := hι.isEmbedding.t2Space
  haveI : Nonempty Z.left := ⟨z.underlying⟩
  haveI : AlgebraicGeometry.IsIntegral Z.left :=
    AlgebraicGeometry.isIntegral_of_isOpenImmersion a.left
  haveI : AlgebraicGeometry.Smooth Z.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth k Z.hom
  haveI : AlgebraicGeometry.LocallyOfFiniteType Z.hom := by
    rw [show Z.hom = a.left ≫ V.hom from a.w.symm]
    infer_instance
  haveI : CompactSpace Z.left := by
    haveI : TopologicalSpace.NoetherianSpace V.left :=
      Stacks.AlgebraicGeometry.noetherianSpace_of_isProper_over_field V.hom
    refine ⟨?_⟩
    rw [a.left.isOpenEmbedding.isEmbedding.isCompact_iff, Set.image_univ]
    exact TopologicalSpace.NoetherianSpace.isCompact _
  haveI : AlgebraicGeometry.QuasiCompact Z.hom :=
    AlgebraicGeometry.quasiCompact_of_compactSpace Z.hom
  haveI : ConnectedSpace (ComplexPoint Z) :=
    (HodgeAtoms.smoothIntegralComplexPointsConnected Z).2
  have hkey : ∀ (y0 : ComplexPoint Z) (B : Set (ComplexPoint Z)) (hy0 : y0 ∈ B),
      IsCompact B →
      (∀ y (hy : y ∈ B), CategoryTheory.IsIso
        (TauCeti.localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hy) (2 * k))) →
      ∀ y ∈ B,
        ((TopPair.ofSubset ({Point.map a y}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
          (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0 ↔
        ((TopPair.ofSubset ({Point.map a y0}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
          (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0 := by
    intro y0 B hy0 hBcompact hBiso y hy
    set B' : Set (ComplexPoint V) := Point.map a '' B with hB'def
    have hB'compact : IsCompact B' := hBcompact.image hι.continuous
    have hB'closed : IsClosed B' := hB'compact.isClosed
    have hB'range : B' ⊆ Set.range (Point.map a) := Set.image_subset_range _ _
    have hpre : (Point.map a) ⁻¹' B' = B := hι.injective.preimage_image B
    haveI : CategoryTheory.IsIso (TauCeti.localHomologyMap (ModuleCat.of ℚ ℚ)
        ⟨Point.map a, hι.continuous⟩ hpre.subset (2 * k)) :=
      TauCeti.isIso_localHomologyMap (ModuleCat.of ℚ ℚ) ⟨Point.map a, hι.continuous⟩ hι hpre
        hB'closed hB'range (2 * k)
    set eMap := TauCeti.localHomologyMap (ModuleCat.of ℚ ℚ)
      ⟨Point.map a, hι.continuous⟩ hpre.subset (2 * k) with heMapdef
    set πB' : ↥((TopPair.ofSubset (B'ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomology
        (ModuleCat.of ℚ ℚ) (2 * k)) :=
      ((TopPair.ofSubset (B'ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
        (ModuleCat.of ℚ ℚ) (2 * k)) δ with hπB'def
    set γ : ↥(TauCeti.localHomology (ModuleCat.of ℚ ℚ) B (2 * k)) :=
      CategoryTheory.inv eMap πB' with hγdef
    have hγ : eMap γ = πB' := by
      rw [hγdef, ← ConcreteCategory.comp_apply, CategoryTheory.IsIso.inv_hom_id,
        ModuleCat.id_apply]
    have hnat : ∀ (w : ComplexPoint Z) (hw : w ∈ B),
        ((TopPair.ofSubset ({Point.map a w}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
            (ModuleCat.of ℚ ℚ) (2 * k)) δ =
          (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hι w (2 * k)).hom
            (TauCeti.localHomologyRestriction (ModuleCat.of ℚ ℚ)
              (Set.singleton_subset_iff.2 hw) (2 * k) γ) := by
      intro w hw
      have h1 : TauCeti.localHomologyRestriction (ModuleCat.of ℚ ℚ)
            (Set.singleton_subset_iff.2 (show Point.map a w ∈ B' from ⟨w, hw, rfl⟩)) (2 * k) (eMap γ) =
          ((TopPair.ofSubset ({Point.map a w}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
            (ModuleCat.of ℚ ℚ) (2 * k)) δ := by
        rw [hγ]
        exact TauCeti.singularHomologyπ_localHomologyRestriction_apply (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 (show Point.map a w ∈ B' from ⟨w, hw, rfl⟩)) (2 * k) δ
      have h2 := TauCeti.localHomologyMap_comp_localHomologyRestriction_singleton_apply
        (ModuleCat.of ℚ ℚ) hι hpre.subset (show Point.map a w ∈ B' from ⟨w, hw, rfl⟩) (2 * k) γ
      exact h1.symm.trans h2
    have hzero : ∀ (w : ComplexPoint Z) (hw : w ∈ B),
        ((TopPair.ofSubset ({Point.map a w}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
            (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0 ↔ γ = 0 := by
      intro w hw
      haveI : CategoryTheory.IsIso (TauCeti.localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hw) (2 * k)) := hBiso w hw
      have hinj1 : Function.Injective
          ⇑(TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hι w (2 * k)).hom :=
        (ModuleCat.mono_iff_injective
          (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hι w (2 * k)).hom).mp
          inferInstance
      have hinj2 : Function.Injective
          ⇑(TauCeti.localHomologyRestriction (ModuleCat.of ℚ ℚ)
            (Set.singleton_subset_iff.2 hw) (2 * k)) :=
        (ModuleCat.mono_iff_injective
          (TauCeti.localHomologyRestriction (ModuleCat.of ℚ ℚ)
            (Set.singleton_subset_iff.2 hw) (2 * k))).mp inferInstance
      rw [hnat w hw]
      constructor
      · intro h
        have h3 : TauCeti.localHomologyRestriction (ModuleCat.of ℚ ℚ)
            (Set.singleton_subset_iff.2 hw) (2 * k) γ = 0 :=
          hinj1 (by rw [h, map_zero])
        exact hinj2 (by rw [h3, map_zero])
      · intro h
        rw [h, map_zero, map_zero]
    exact (hzero y hy).trans (hzero y0 hy0).symm
  set E : Set (ComplexPoint Z) := {y | ((TopPair.ofSubset
    ({Point.map a y}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
      (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0} with hEdef
  have hEopen : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro y0 hy0
    obtain ⟨B, hBnhd, hBcompact, hBiso⟩ :=
      TauCeti.exists_isCompact_mem_nhds_isIso_localHomologyRestriction (E := Fin k → ℂ) (ModuleCat.of ℚ ℚ) y0 (2 * k)
    refine Filter.mem_of_superset hBnhd (fun y hy => ?_)
    exact (hkey y0 B (mem_of_mem_nhds hBnhd) hBcompact hBiso y hy).mpr hy0
  have hEcomplopen : IsOpen Eᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro y0 hy0
    obtain ⟨B, hBnhd, hBcompact, hBiso⟩ :=
      TauCeti.exists_isCompact_mem_nhds_isIso_localHomologyRestriction (E := Fin k → ℂ) (ModuleCat.of ℚ ℚ) y0 (2 * k)
    refine Filter.mem_of_superset hBnhd (fun y hy => ?_)
    exact fun hyE => hy0 ((hkey y0 B (mem_of_mem_nhds hBnhd) hBcompact hBiso y hy).mp hyE)
  have hEclopen : IsClopen E := ⟨(compl_compl E) ▸ isClosed_compl_iff.mpr hEcomplopen, hEopen⟩
  have hzE : z ∈ E := hδ0
  have hEuniv : E = Set.univ := hEclopen.eq_univ ⟨z, hzE⟩
  have hprop : ∀ y : ComplexPoint Z,
      ((TopPair.ofSubset ({Point.map a y}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
        (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0 := by
    intro y
    have hyE : y ∈ E := by
      rw [hEuniv]
      exact Set.mem_univ y
    exact hyE
  exact hprop

/-- If a homology class of `V(C)` has vanishing local image at every point of the smooth
locus `Z(C)`, then its image in the relative homology of the neighbourhood `A` of the complement
vanishes, by excision along the open embedding `a` applied to the compact set `Aᶜ`. -/
private theorem singularHomologyπ_eq_zero_of_local {k : ℕ} {V Z : Over (Spec ↧ℂ)}
    [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
    [SmoothOfRelativeDimension k Z.hom] (a : Z ⟶ V) [IsOpenImmersion a.left]
    (hι : Topology.IsOpenEmbedding (Point.map a)) {A : Set (ComplexPoint V)} (hAopen : IsOpen A)
    (hDA : (Set.range (Point.map a))ᶜ ⊆ A)
    (δ : ↥((TopCat.toSSet.obj (TopCat.of (ComplexPoint V))).homology (ModuleCat.of ℚ ℚ) (2 * k)))
    (hprop : ∀ y : ComplexPoint Z,
      ((TopPair.ofSubset ({Point.map a y}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
        (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0) :
    ((TopPair.ofSubset A).singularHomologyπ (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0 := by
  classical
  haveI : CompactSpace (ComplexPoint V) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace
  haveI : T2Space (ComplexPoint Z) := hι.isEmbedding.t2Space
  have hfinrank : Module.finrank ℝ (Fin k → ℂ) = 2 * k := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    ring
  have hAcomplrange : Aᶜ ⊆ Set.range (Point.map a) := by
    have h := Set.compl_subset_compl.mpr hDA
    rwa [compl_compl] at h
  have hKpre : IsCompact ((Point.map a) ⁻¹' Aᶜ) := by
    rw [hι.isEmbedding.isCompact_iff, Set.image_preimage_eq_of_subset hAcomplrange]
    exact hAopen.isClosed_compl.isCompact
  have h0 : ((TopPair.ofSubset (Aᶜᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
        (ModuleCat.of ℚ ℚ) (2 * k)) δ = 0 := by
    have hαβ : ∀ x : ComplexPoint Z, ∀ hx : Point.map a x ∈ Aᶜ,
        TauCeti.localHomologyRestriction (ModuleCat.of ℚ ℚ)
            (Set.singleton_subset_iff.2 hx) (2 * k)
            (((TopPair.ofSubset (Aᶜᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
              (ModuleCat.of ℚ ℚ) (2 * k)) δ) = 0 := by
      intro x hx
      have h1 := TauCeti.singularHomologyπ_localHomologyRestriction_apply (ModuleCat.of ℚ ℚ)
        (Set.singleton_subset_iff.2 hx) (2 * k) δ
      exact h1.trans (hprop x)
    have hext := TauCeti.localHomology_ext_of_isOpenEmbedding (ModuleCat.of ℚ ℚ)
      (M := ComplexPoint Z) (E := Fin k → ℂ) (X := ComplexPoint V) (ι := Point.map a)
      (n := 2 * k) hfinrank hι hAopen.isClosed_compl hAcomplrange hKpre
      (β := 0) (by
        intro x hx
        rw [hαβ x hx, map_zero])
    exact hext
  rwa [compl_compl] at h0

/-- A top homology class of an integral projective variety is detected at a smooth point. -/
@[blueprint "integral_projective_top_homology_injective"]
theorem integral_projective_top_homology_injective
    (k : ℕ) (V : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
    (hDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (Z : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension k Z.hom]
    (a : Z ⟶ V) [IsOpenImmersion a.left] (z : ComplexPoint Z) :
    Function.Injective
      (relativeHomologyProjection ℚ (pointComplementPair (Point.map a z)) (2 * k)) := by
  classical
  have hproj := relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℚ
    (pointComplementPair (Point.map a z)) (2 * k)
  suffices h : Function.Injective
      ((pointComplementPair (Point.map a z)).singularHomologyπ (ModuleCat.of ℚ ℚ) (2 * k)) by
    have h2 : Function.Injective
        (relativeHomologyProjection ℚ (pointComplementPair (Point.map a z)) (2 * k) ≫
          (relativeHomologyTauCetiIso ℚ (pointComplementPair (Point.map a z)) (2 * k)).hom) := by
      rw [hproj]
      exact h
    exact Function.Injective.of_comp (by simpa using h2)
  obtain ⟨hι, _hrange⟩ := pointMap_isOpenEmbedding_and_range a
  obtain ⟨A, hAopen, hDA, F, hhom⟩ := exists_open_homotopyThroughComplement hDim a z
  obtain ⟨W', i', _hc, _hp, _hr, _hd, _he, hD⟩ := exists_complement_vanishing hDim a z
  have hinjA := singularHomologyProjection_injective_of_factor_homotopy (2 * k) hD F hhom
  haveI : CompactSpace (ComplexPoint V) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace
  haveI : T2Space (ComplexPoint V) := inferInstance
  haveI : T2Space (ComplexPoint Z) := hι.isEmbedding.t2Space
  intro α β hab
  have hδ0 : ((TopPair.ofSubset ({Point.map a z}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
      (ModuleCat.of ℚ ℚ) (2 * k)) (α - β) = 0 := by
    show ((pointComplementPair (Point.map a z)).singularHomologyπ (ModuleCat.of ℚ ℚ) (2 * k))
      (α - β) = 0
    rw [map_sub, hab, sub_self]
  have hprop : ∀ y : ComplexPoint Z,
      ((TopPair.ofSubset ({Point.map a y}ᶜ : Set (TopCat.of (ComplexPoint V)))).singularHomologyπ
        (ModuleCat.of ℚ ℚ) (2 * k)) (α - β) = 0 :=
    singularHomologyπ_compl_singleton_eq_zero_of_point a hι z (α - β) hδ0
  have hfinrank : Module.finrank ℝ (Fin k → ℂ) = 2 * k := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    ring
  have hAcomplrange : Aᶜ ⊆ Set.range (Point.map a) := by
    have h := Set.compl_subset_compl.mpr hDA
    rwa [compl_compl] at h
  have hKpre : IsCompact ((Point.map a) ⁻¹' Aᶜ) := by
    rw [hι.isEmbedding.isCompact_iff, Set.image_preimage_eq_of_subset hAcomplrange]
    exact hAopen.isClosed_compl.isCompact
  have hπA := singularHomologyπ_eq_zero_of_local a hι hAopen hDA (α - β) hprop
  exact sub_eq_zero.mp (hinjA (by rw [hπA]; exact (map_zero _).symm))
