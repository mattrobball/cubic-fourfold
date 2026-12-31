module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Units
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import Mathlib.Geometry.Manifold.Sheaf.Smooth

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- For a smooth complex line bundle on a real manifold, the transition maps of the canonical
trivializations `trivializationAt ℂ E x` are represented by sections of the native sheaf of
nowhere-zero smooth complex-valued functions on their overlap, and those sections satisfy the
Čech 1-cocycle identity. The scalar is the actual coordinate-change linear equivalence evaluated
at `1`; the cover is the cover by the base sets of these bundle trivializations. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.smooth_line_bundle_transition_class.transition_cocycle"]
theorem smoothLineBundleTransitionCocycle
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (_hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    let I := 𝓘(ℝ, Fin d → ℝ)
    let J := Opens.grothendieckTopology (TopCat.of M)
    let S := smoothSheafCommRing I (𝓘(ℝ, ℂ)) M ℂ
    let F := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj S
    let U : M → Opens M := fun x =>
      ⟨(trivializationAt ℂ E x).baseSet,
        (trivializationAt ℂ E x).open_baseSet⟩
    ∃ g : ∀ i j, F.obj.obj (op (U i ⊓ U j)),
      (∀ i j (x : ↥(U i ⊓ U j)),
        ((Additive.toMul (g i j) : (S.obj.obj (op (U i ⊓ U j)))ˣ).val x) =
          (Bundle.Trivialization.coordChangeL ℂ (trivializationAt ℂ E i)
            (trivializationAt ℂ E j) x.1) 1) ∧
      ∀ i j k,
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op
            (g i j) +
          F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
            le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (g j k) =
          F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
            le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (g i k) := by
  let I := 𝓘(ℝ, Fin d → ℝ)
  let J := Opens.grothendieckTopology (TopCat.of M)
  let S := smoothSheafCommRing I (𝓘(ℝ, ℂ)) M ℂ
  let F := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj S
  let U : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet,
      (trivializationAt ℂ E x).open_baseSet⟩
  let e : M → Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → M) :=
    fun x => trivializationAt ℂ E x
  let gMap : ∀ i j : M, C^∞⟮I, (U i ⊓ U j : Opens M); 𝓘(ℝ, ℂ), ℂ⟯ := fun i j =>
    ⟨fun x => (e i).coordChangeL ℂ (e j) x.1 1, by
      have hR : ContMDiff I 𝓘(ℝ, ℂ) ∞
          (fun x : ↥(U i ⊓ U j) => (e i).coordChangeL ℝ (e j) x.1 (1 : ℂ)) :=
        (contMDiff_subtype_val.coordChangeL (e := e i) (e' := e j)
          (fun x : ↥(U i ⊓ U j) => x.2.1) (fun x : ↥(U i ⊓ U j) => x.2.2)).clm_apply contMDiff_const
      refine hR.congr (fun x => ?_)
      rw [(e i).coordChangeL_apply' (e j) ⟨x.2.1, x.2.2⟩,
        (e i).coordChangeL_apply' (e j) ⟨x.2.1, x.2.2⟩]⟩
  let gInv : ∀ i j : M, C^∞⟮I, (U i ⊓ U j : Opens M); 𝓘(ℝ, ℂ), ℂ⟯ := fun i j =>
    ⟨fun x => (e j).coordChangeL ℂ (e i) x.1 1, by
      have hR : ContMDiff I 𝓘(ℝ, ℂ) ∞
          (fun x : ↥(U i ⊓ U j) => (e j).coordChangeL ℝ (e i) x.1 (1 : ℂ)) :=
        (contMDiff_subtype_val.coordChangeL (e := e j) (e' := e i)
          (fun x : ↥(U i ⊓ U j) => x.2.2) (fun x : ↥(U i ⊓ U j) => x.2.1)).clm_apply contMDiff_const
      refine hR.congr (fun x => ?_)
      rw [(e j).coordChangeL_apply' (e i) ⟨x.2.2, x.2.1⟩,
        (e j).coordChangeL_apply' (e i) ⟨x.2.2, x.2.1⟩]⟩
  have hcomp : ∀ (i j k : M) (x : M)
      (hi : x ∈ (e i).baseSet) (hj : x ∈ (e j).baseSet) (hk : x ∈ (e k).baseSet),
      (e i).coordChangeL ℂ (e j) x 1 * (e j).coordChangeL ℂ (e k) x 1 =
        (e i).coordChangeL ℂ (e k) x 1 := by
    intro i j k x hi hj hk
    rw [← smul_eq_mul, ← ((e j).coordChangeL ℂ (e k) x).map_smul, smul_eq_mul, mul_one]
    rw [(e i).coordChangeL_apply (e j) ⟨hi, hj⟩, (e j).coordChangeL_apply (e k) ⟨hj, hk⟩,
      (e i).coordChangeL_apply (e k) ⟨hi, hk⟩]
    rw [(e j).symm_apply_apply_mk hj]
  have hself : ∀ (i : M) (x : M) (hi : x ∈ (e i).baseSet),
      (e i).coordChangeL ℂ (e i) x 1 = 1 := by
    intro i x hi
    rw [(e i).coordChangeL_apply (e i) ⟨hi, hi⟩, (e i).apply_mk_symm hi]
  let cocycle : ∀ i j : M, F.obj.obj (op (U i ⊓ U j)) := fun i j =>
    Additive.ofMul
      { val := gMap i j
        inv := gInv i j
        val_inv := ContMDiffMap.ext fun x =>
          (hcomp i j i x.1 x.2.1 x.2.2 x.2.1).trans (hself i x.1 x.2.1)
        inv_val := ContMDiffMap.ext fun x =>
          (hcomp j i j x.1 x.2.2 x.2.1 x.2.2).trans (hself j x.1 x.2.2) }
  refine ⟨cocycle, fun _ _ _ => rfl, fun i j k => ?_⟩
  exact Units.ext (ContMDiffMap.ext fun x =>
    hcomp i j k x.1 x.2.1.1 x.2.1.2 x.2.2)

end HodgeAtoms
