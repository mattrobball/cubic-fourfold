module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.VectorBundle.Basic

public section

open Bundle

namespace HodgeAtoms

/-- Frame-change relation for a fibrewise complex-linear isomorphism between two complex
line bundles: the coordinate `aᵢ` of the isomorphism applied to the `i`-th frame vector,
measured in the `i`-th trivialization of the target, is nonzero, and changing both frames
from `i` to `j` conjugates the transition scalars by `aᵢ` and `aⱼ`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.frame_change"]
theorem classifyingTransferBoundaryNaturalityFrameChange
    {M : Type} [TopologicalSpace M]
    {E K : M → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)]
    [∀ x, TopologicalSpace (K x)] [TopologicalSpace (TotalSpace ℂ K)]
    (φ : ∀ x, E x ≃ₗ[ℂ] K x)
    {ei ej : Trivialization ℂ (Bundle.TotalSpace.proj : TotalSpace ℂ E → M)}
    {ki kj : Trivialization ℂ (Bundle.TotalSpace.proj : TotalSpace ℂ K → M)}
    [ei.IsLinear ℂ] [ej.IsLinear ℂ] [ki.IsLinear ℂ] [kj.IsLinear ℂ]
    {x : M}
    (hei : x ∈ ei.baseSet) (hej : x ∈ ej.baseSet)
    (hki : x ∈ ki.baseSet) (hkj : x ∈ kj.baseSet) :
    ki.linearEquivAt ℂ x hki (φ x ((ei.linearEquivAt ℂ x hei).symm 1)) ≠ 0 ∧
      kj.linearEquivAt ℂ x hkj (φ x ((ej.linearEquivAt ℂ x hej).symm 1)) *
          ei.coordChangeL ℂ ej x 1 =
        ki.coordChangeL ℂ kj x 1 *
          ki.linearEquivAt ℂ x hki (φ x ((ei.linearEquivAt ℂ x hei).symm 1)) := by
  have hmul : ∀ (F : ℂ ≃ₗ[ℂ] ℂ) (c : ℂ), F c = c * F 1 := by
    intro F c
    calc F c = F (c • (1 : ℂ)) := by simp
      _ = c • F 1 := by rw [map_smul]
      _ = c * F 1 := smul_eq_mul ..
  have hgE : ei.coordChangeL ℂ ej x 1 =
      ((ei.linearEquivAt ℂ x hei).symm.trans (ej.linearEquivAt ℂ x hej)) 1 := by
    rw [ei.coordChangeL_apply ej ⟨hei, hej⟩]
    simp
  have hgK : ki.coordChangeL ℂ kj x 1 =
      ((ki.linearEquivAt ℂ x hki).symm.trans (kj.linearEquivAt ℂ x hkj)) 1 := by
    rw [ki.coordChangeL_apply kj ⟨hki, hkj⟩]
    simp
  have hcomp :
      ((ei.linearEquivAt ℂ x hei).symm.trans (ej.linearEquivAt ℂ x hej)).trans
          ((ej.linearEquivAt ℂ x hej).symm.trans ((φ x).trans (kj.linearEquivAt ℂ x hkj))) =
        ((ei.linearEquivAt ℂ x hei).symm.trans ((φ x).trans (ki.linearEquivAt ℂ x hki))).trans
          ((ki.linearEquivAt ℂ x hki).symm.trans (kj.linearEquivAt ℂ x hkj)) := by
    ext v
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have h1 := congr_arg (fun F : ℂ ≃ₗ[ℂ] ℂ => F (1 : ℂ)) hcomp
  have key :
      ((ei.linearEquivAt ℂ x hei).symm.trans (ej.linearEquivAt ℂ x hej)) 1 *
          ((ej.linearEquivAt ℂ x hej).symm.trans ((φ x).trans (kj.linearEquivAt ℂ x hkj))) 1 =
        ((ei.linearEquivAt ℂ x hei).symm.trans ((φ x).trans (ki.linearEquivAt ℂ x hki))) 1 *
          ((ki.linearEquivAt ℂ x hki).symm.trans (kj.linearEquivAt ℂ x hkj)) 1 := by
    rw [← hmul ((ej.linearEquivAt ℂ x hej).symm.trans ((φ x).trans (kj.linearEquivAt ℂ x hkj)))
        (((ei.linearEquivAt ℂ x hei).symm.trans (ej.linearEquivAt ℂ x hej)) 1),
      ← hmul ((ki.linearEquivAt ℂ x hki).symm.trans (kj.linearEquivAt ℂ x hkj))
        (((ei.linearEquivAt ℂ x hei).symm.trans ((φ x).trans (ki.linearEquivAt ℂ x hki))) 1)]
    exact h1
  refine ⟨?_, ?_⟩
  · intro h
    have h10 : (1 : ℂ) = 0 := by
      apply ((ei.linearEquivAt ℂ x hei).symm.trans ((φ x).trans (ki.linearEquivAt ℂ x hki))).injective
      simp only [map_zero]
      exact h
    exact one_ne_zero h10
  · calc kj.linearEquivAt ℂ x hkj (φ x ((ej.linearEquivAt ℂ x hej).symm 1)) *
          ei.coordChangeL ℂ ej x 1
        = ((ej.linearEquivAt ℂ x hej).symm.trans ((φ x).trans (kj.linearEquivAt ℂ x hkj))) 1 *
            ((ei.linearEquivAt ℂ x hei).symm.trans (ej.linearEquivAt ℂ x hej)) 1 := by
          rw [hgE]
          simp only [LinearEquiv.trans_apply]
      _ = ((ei.linearEquivAt ℂ x hei).symm.trans (ej.linearEquivAt ℂ x hej)) 1 *
            ((ej.linearEquivAt ℂ x hej).symm.trans ((φ x).trans (kj.linearEquivAt ℂ x hkj))) 1 :=
          mul_comm _ _
      _ = ((ei.linearEquivAt ℂ x hei).symm.trans ((φ x).trans (ki.linearEquivAt ℂ x hki))) 1 *
            ((ki.linearEquivAt ℂ x hki).symm.trans (kj.linearEquivAt ℂ x hkj)) 1 := key
      _ = ((ki.linearEquivAt ℂ x hki).symm.trans (kj.linearEquivAt ℂ x hkj)) 1 *
            ((ei.linearEquivAt ℂ x hei).symm.trans ((φ x).trans (ki.linearEquivAt ℂ x hki))) 1 :=
          mul_comm _ _
      _ = ki.coordChangeL ℂ kj x 1 *
            ki.linearEquivAt ℂ x hki (φ x ((ei.linearEquivAt ℂ x hei).symm 1)) := by
          rw [hgK]
          simp only [LinearEquiv.trans_apply]

end HodgeAtoms
