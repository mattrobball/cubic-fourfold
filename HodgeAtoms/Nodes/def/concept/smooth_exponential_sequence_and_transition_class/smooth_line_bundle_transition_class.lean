module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Units
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechPair_cechCochainOfPairs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3_public.cechD_neg_eq_zero_of_pairs

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The smooth transition class of a smooth rank-one line bundle over a normed coefficient field.
It is the class in degree-one sheaf cohomology of the sheaf of units of smooth coefficient-valued
functions, constructed from the actual coordinate changes on the canonical trivializations. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.smooth_line_bundle_transition_class"]
noncomputable def smoothLineBundleTransitionClass
    {k : Type} [NontriviallyNormedField k]
    {V : Type} [NormedAddCommGroup V] [NormedSpace k V]
    {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners k V H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra k K]
    [ContMDiffRing 𝓘(k, K) ∞ K]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module K (E x)]
    [∀ x, Module k (E x)] [∀ x, IsScalarTower k K (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace K E)]
    [FiberBundle K E] [VectorBundle K K E] [VectorBundle k K E]
    [ContMDiffVectorBundle ∞ K E I]
    (_hline : ∀ x, Module.finrank K (E x) = 1) :
    let J := Opens.grothendieckTopology (TopCat.of M)
    let S := smoothSheafCommRing I 𝓘(k, K) M K
    let F := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj S
    Sheaf.H F 1 := by
  let J := Opens.grothendieckTopology (TopCat.of M)
  let S := smoothSheafCommRing I 𝓘(k, K) M K
  let F := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj S
  let U : M → Opens M := fun x =>
    ⟨(trivializationAt K E x).baseSet,
      (trivializationAt K E x).open_baseSet⟩
  have hU : ∀ x : M, ∃ i, x ∈ U i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt K E x⟩
  let e : M → Trivialization K (Bundle.TotalSpace.proj : Bundle.TotalSpace K E → M) :=
    fun x => trivializationAt K E x
  let gMap : ∀ i j : M, C^∞⟮I, (U i ⊓ U j : Opens M); 𝓘(k, K), K⟯ := fun i j =>
    ⟨fun x => (e i).coordChangeL K (e j) x.1 1, by
      have hR : ContMDiff I 𝓘(k, K) ∞
          (fun x : ↥(U i ⊓ U j) => (e i).coordChangeL k (e j) x.1 (1 : K)) :=
        (contMDiff_subtype_val.coordChangeL (e := e i) (e' := e j)
          (fun x : ↥(U i ⊓ U j) => x.2.1) (fun x : ↥(U i ⊓ U j) => x.2.2)).clm_apply contMDiff_const
      refine hR.congr (fun x => ?_)
      rw [(e i).coordChangeL_apply' (e j) ⟨x.2.1, x.2.2⟩,
        (e i).coordChangeL_apply' (e j) ⟨x.2.1, x.2.2⟩]⟩
  let gInv : ∀ i j : M, C^∞⟮I, (U i ⊓ U j : Opens M); 𝓘(k, K), K⟯ := fun i j =>
    ⟨fun x => (e j).coordChangeL K (e i) x.1 1, by
      have hR : ContMDiff I 𝓘(k, K) ∞
          (fun x : ↥(U i ⊓ U j) => (e j).coordChangeL k (e i) x.1 (1 : K)) :=
        (contMDiff_subtype_val.coordChangeL (e := e j) (e' := e i)
          (fun x : ↥(U i ⊓ U j) => x.2.2) (fun x : ↥(U i ⊓ U j) => x.2.1)).clm_apply contMDiff_const
      refine hR.congr (fun x => ?_)
      rw [(e j).coordChangeL_apply' (e i) ⟨x.2.2, x.2.1⟩,
        (e j).coordChangeL_apply' (e i) ⟨x.2.2, x.2.1⟩]⟩
  have hcomp : ∀ (i j k : M) (x : M)
      (hi : x ∈ (e i).baseSet) (hj : x ∈ (e j).baseSet) (hk : x ∈ (e k).baseSet),
      (e i).coordChangeL K (e j) x 1 * (e j).coordChangeL K (e k) x 1 =
        (e i).coordChangeL K (e k) x 1 := by
    intro i j k x hi hj hk
    rw [← smul_eq_mul, ← ((e j).coordChangeL K (e k) x).map_smul, smul_eq_mul, mul_one]
    rw [(e i).coordChangeL_apply (e j) ⟨hi, hj⟩, (e j).coordChangeL_apply (e k) ⟨hj, hk⟩,
      (e i).coordChangeL_apply (e k) ⟨hi, hk⟩]
    rw [(e j).symm_apply_apply_mk hj]
  have hself : ∀ (i : M) (x : M) (hi : x ∈ (e i).baseSet),
      (e i).coordChangeL K (e i) x 1 = 1 := by
    intro i x hi
    rw [(e i).coordChangeL_apply (e i) ⟨hi, hi⟩, (e i).apply_mk_symm hi]
  let cocyclePair : ∀ i j : M, F.obj.obj (op (U i ⊓ U j)) := fun i j =>
    Additive.ofMul
      { val := gMap i j
        inv := gInv i j
        val_inv := ContMDiffMap.ext fun x =>
          (hcomp i j i x.1 x.2.1 x.2.2 x.2.1).trans (hself i x.1 x.2.1)
        inv_val := ContMDiffMap.ext fun x =>
          (hcomp j i j x.1 x.2.2 x.2.1 x.2.2).trans (hself j x.1 x.2.2) }
  let cocycle : TopCat.Presheaf.CechCochain (X := TopCat.of M) U F.obj 1 :=
    cechCochainOfPairs cocyclePair
  have hcocycle : ∀ i j k : M,
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op
          (cechPair cocycle i j) +
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocycle j k) =
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocycle i k) := by
    intro i j k
    simp only [cocycle, cechPair_cechCochainOfPairs]
    exact Units.ext (ContMDiffMap.ext fun x =>
      hcomp i j k x.1 x.2.1.1 x.2.1.2 x.2.2)
  exact TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U) (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) F (-cocycle)
          (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U F.obj cocycle hcocycle)

end HodgeAtoms
