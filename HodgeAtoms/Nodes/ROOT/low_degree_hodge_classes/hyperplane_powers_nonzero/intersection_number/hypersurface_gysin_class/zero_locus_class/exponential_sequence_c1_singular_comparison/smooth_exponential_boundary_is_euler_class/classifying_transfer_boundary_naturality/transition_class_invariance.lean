module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.smooth_line_bundle_transition_class
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child4
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.smooth_line_bundle_transition_class.transition_cocycle
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.frame_change
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.smooth_frame_change
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.gauge_relation_eq_of_frame_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCochainOfPairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechPair_cechCochainOfPairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3_public.cechD_neg_eq_zero_of_pairs
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import SymplecticGeometry.Geometry.Manifold.Algebra.Inv

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopCat.Presheaf
open scoped ContDiff Manifold

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- Sealed units sheaf of smooth complex functions on `M`. -/
private noncomputable def classifyingTransferCanonicalUnitsSheaf
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] :=
  (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of M))).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ)

/-- Sealed cover by base sets of the canonical trivializations of `E`. -/
private noncomputable def classifyingTransferCanonicalCover
    {M : Type} [TopologicalSpace M]
    (E : M → Type) [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] :
    M → Opens M :=
  fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩

/-- Sealed Čech 1-cochain assembled from pair sections on the canonical cover. -/
private noncomputable def classifyingTransferCanonicalCocycle
    {M : Type} [TopologicalSpace M]
    (E : M → Type) [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
    {d : ℕ} [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (g : ∀ i j : M,
      (classifyingTransferCanonicalUnitsSheaf d M).obj.obj
        (op (classifyingTransferCanonicalCover E i ⊓
          classifyingTransferCanonicalCover E j))) :=
  cechCochainOfPairs (U := classifyingTransferCanonicalCover E)
    (P := (classifyingTransferCanonicalUnitsSheaf d M).obj) g

/-- For one smooth complex line bundle, the Čech class of the negated cocycle built from
sections representing the coordinate changes of the canonical trivializations equals the
smooth transition class. -/
private theorem smoothTransitionClass_eq_cechToH_of_canonicalCocycle
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    let S := smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ
    let F := classifyingTransferCanonicalUnitsSheaf d M
    let U := classifyingTransferCanonicalCover E
    ∀ g : ∀ i j : M, F.obj.obj (op (U i ⊓ U j)),
      (∀ i j (x : ↥(U i ⊓ U j)),
        ((Additive.toMul (g i j) : (S.obj.obj (op (U i ⊓ U j)))ˣ).val x) =
          (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1) →
      (∀ i j k : M,
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op
            (g i j) +
          F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
            le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (g j k) =
          F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
            le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (g i k)) →
      ∃ hc : TopCat.Presheaf.cechD U F.obj 1
          (-(cechCochainOfPairs (U := U) (P := F.obj) g)) = 0,
        TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U)
            (top_unique fun x _ => Opens.mem_iSup.mpr
              (⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩ :
                ∃ i, x ∈ U i)) F
            (-(cechCochainOfPairs (U := U) (P := F.obj) g)) hc =
          smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E hline := by
  intro S F U g hgVal hgCoc
  have hU : ∀ x : M, ∃ i, x ∈ U i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩
  have hatlas : ∀ i : M, (trivializationAt ℂ E i).toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas
        (TotalSpace ℂ E) := fun i =>
    Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
      𝓘(ℝ, Fin d → ℝ) ∞ (trivializationAt ℂ E i)
  have hbase : ∀ i : M, (trivializationAt ℂ E i).baseSet = (U i : Set M) :=
    fun i => rfl
  -- Seal the cocycle as a constant so both independence applications share one term.
  let cocycle := classifyingTransferCanonicalCocycle E g
  have hcocycle_eq : cocycle = cechCochainOfPairs (U := U) (P := F.obj) g := rfl
  have hval : ∀ (i j : M) (x : ↥(U i ⊓ U j)),
      (((Additive.toMul (cechPair cocycle i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1 := by
    intro i j x
    rw [hcocycle_eq, cechPair_cechCochainOfPairs]
    exact hgVal i j x
  have hcoc : ∀ i j k : M,
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op
          (cechPair cocycle i j) +
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
          (cechPair cocycle j k) =
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
          (cechPair cocycle i k) := by
    intro i j k
    rw [hcocycle_eq]
    simp only [cechPair_cechCochainOfPairs]
    exact hgCoc i j k
  have hc : TopCat.Presheaf.cechD U F.obj 1 (-cocycle) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U F.obj cocycle hcoc
  have hclass : TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U)
      (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) F (-cocycle) hc =
      smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E hline :=
    (smoothLineBundleTransitionClass_independent_of_trivializations
      d M E hline M M U hU (fun i => trivializationAt ℂ E i) hatlas hbase
      cocycle hval hcoc
      U hU (fun i => trivializationAt ℂ E i) hatlas hbase
      cocycle hval hcoc).2
  exact ⟨hc, hclass⟩

/-- Isomorphic smooth complex line bundles on one real smooth manifold have the same
smooth transition class. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.transition_class_invariance"]
theorem classifyingTransferBoundaryNaturalityTransitionClassInvariance
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (E' : M → Type) [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace ℂ E')]
    [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E'] [VectorBundle ℝ ℂ E']
    [ContMDiffVectorBundle ∞ ℂ E' 𝓘(ℝ, Fin d → ℝ)]
    (hline' : ∀ x, Module.finrank ℂ (E' x) = 1)
    (φ : ∀ x, E x ≃ₗ[ℂ] E' x)
    (hφ : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : TotalSpace ℂ E => (⟨z.1, φ z.1 z.2⟩ : TotalSpace ℂ E'))) :
    smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E hline =
      smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E' hline' := by
  let S := smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ
  -- Unfolded cover/sheaf (same as smoothLineBundleTransitionCocycle) so rewrites stay
  -- type-correct at implicit transparency; sealed defs are used only in the private helper.
  let F := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of M))).obj S
  let UE : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
  let UE' : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E' x).baseSet, (trivializationAt ℂ E' x).open_baseSet⟩
  have hUE : ∀ x : M, ∃ i, x ∈ UE i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩
  have hUE' : ∀ x : M, ∃ i, x ∈ UE' i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E' x⟩
  obtain ⟨gE, hgEval, hgCoc⟩ := smoothLineBundleTransitionCocycle d M E hline
  obtain ⟨gE', hgEval', hgCoc'⟩ := smoothLineBundleTransitionCocycle d M E' hline'
  obtain ⟨hcE, hclassE⟩ := smoothTransitionClass_eq_cechToH_of_canonicalCocycle
    d M E hline gE hgEval hgCoc
  obtain ⟨hcE', hclassE'⟩ := smoothTransitionClass_eq_cechToH_of_canonicalCocycle
    d M E' hline' gE' hgEval' hgCoc'
  let V : M → Opens M := fun i => UE i ⊓ UE' i
  have hV : ∀ x : M, ∃ i, x ∈ V i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x,
      FiberBundle.mem_baseSet_trivializationAt ℂ E' x⟩
  let aFun : ∀ i : M, ↥(V i) → ℂ := fun i y =>
    (trivializationAt ℂ E' i).linearEquivAt ℂ y.1 y.2.2
      (φ y.1 (((trivializationAt ℂ E i).linearEquivAt ℂ y.1 y.2.1).symm 1))
  have haSmooth : ∀ i : M, ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞ (aFun i) := by
    classical
    intro i
    intro y
    have hAt := classifyingTransferBoundaryNaturalitySmoothFrameChange d M E E'
      (trivializationAt ℂ E i) (trivializationAt ℂ E' i)
      (Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
        𝓘(ℝ, Fin d → ℝ) ∞ (trivializationAt ℂ E i))
      (Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
        𝓘(ℝ, Fin d → ℝ) ∞ (trivializationAt ℂ E' i))
      φ hφ (x := y.1) ⟨y.2.1, y.2.2⟩
    have hcomp := hAt.comp y contMDiff_subtypeVal.contMDiffAt
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with z
    show aFun i z = (if hy : z.1 ∈ (trivializationAt ℂ E i).baseSet ∩
          (trivializationAt ℂ E' i).baseSet then
        (trivializationAt ℂ E' i).linearEquivAt ℂ z.1 hy.2
          (φ z.1 (((trivializationAt ℂ E i).linearEquivAt ℂ z.1 hy.1).symm 1)) else 0)
    rw [dite_eq_left ⟨z.2.1, z.2.2⟩]
  have haNe : ∀ (i : M) (y : ↥(V i)), aFun i y ≠ 0 := fun i y =>
    (classifyingTransferBoundaryNaturalityFrameChange φ
      (ei := trivializationAt ℂ E i) (ej := trivializationAt ℂ E i)
      (ki := trivializationAt ℂ E' i) (kj := trivializationAt ℂ E' i)
      y.2.1 y.2.1 y.2.2 y.2.2).1
  let aUnit : ∀ i : M, (S.obj.obj (op (V i)))ˣ := fun i =>
    { val := ⟨aFun i, haSmooth i⟩
      inv := ⟨fun y => (aFun i y)⁻¹, (haSmooth i).inv₀ (haNe i)⟩
      val_inv := ContMDiffMap.ext fun y => mul_inv_cancel₀ (haNe i y)
      inv_val := ContMDiffMap.ext fun y => inv_mul_cancel₀ (haNe i y) }
  let s : ∀ i : M, F.obj.obj (op (V i)) := fun i => Additive.ofMul (aUnit i)
  let p₁ : ∀ v w : M, F.obj.obj (op (V v ⊓ V w)) := fun v w =>
    F.obj.map (homOfLE (show V v ⊓ V w ≤ UE' v ⊓ UE' w from
      le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans inf_le_right)
        ((inf_le_right : V v ⊓ V w ≤ V w).trans inf_le_right))).op (gE' v w)
  let p₂ : ∀ v w : M, F.obj.obj (op (V v ⊓ V w)) := fun v w =>
    F.obj.map (homOfLE (show V v ⊓ V w ≤ UE v ⊓ UE w from
      le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans inf_le_left)
        ((inf_le_right : V v ⊓ V w ≤ V w).trans inf_le_left))).op (gE v w)
  have hrel := gaugeRelation_eq_of_frameChange d M E E' φ s p₁ p₂ (fun i y => rfl)
    (fun v w x => hgEval' v w ⟨x.1, x.2.1.2, x.2.2.2⟩)
    (fun v w x => hgEval v w ⟨x.1, x.2.1.1, x.2.2.1⟩)
  have hgauge := cechToH_eq_of_gauge_refine UE' hUE' UE hUE F
    (cechCochainOfPairs gE') (cechCochainOfPairs gE) hcE' hcE V hV id id
    (fun v => inf_le_right) (fun v => inf_le_left) p₁ p₂
    (by
      intro v w
      dsimp only [id]
      rw [cechPair_cechCochainOfPairs])
    (by
      intro v w
      dsimp only [id]
      rw [cechPair_cechCochainOfPairs])
    s hrel
  rw [← hclassE, ← hclassE']
  exact hgauge.symm

end HodgeAtoms
