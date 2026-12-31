module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame
public import Mathlib.Topology.Sets.OpenCover

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.fiber_equivalences_from_compatible_frames.fiber_equivalences_from_compatible_frames_basis_transport

@[expose] public section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The continuous linear equivalences sending the pulled-back frames to the source frames agree
on overlaps when the frames have the same transition scalars. -/
@[blueprint "fiber_equivalences_from_compatible_frames"]
theorem fiber_equivalences_from_compatible_frames
    {d e : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace (Fin e → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin e → ℂ) ω Y]
    (f : C^ω⟮𝓘(ℂ, Fin d → ℂ), X; 𝓘(ℂ, Fin e → ℂ), Y⟯)
    (E : Y → Type) [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin e → ℂ)]
    (F : X → Type) [∀ x, AddCommMonoid (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, TopologicalSpace (F x)] [TopologicalSpace (TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ, Fin d → ℂ)]
    {ι : Type} (U : ι → Opens X) (V : ι → Opens Y) (hU : IsOpenCover U)
    (hUV : ∀ i (x : U i), f x.1 ∈ V i)
    (s : ∀ i, LocalFrame e Y E (V i)) (t : ∀ i, LocalFrame d X F (U i))
    (c : ∀ i k, (U i ⊓ U k : Opens X) → ℂ)
    (hc : ∀ i k (x : (U i ⊓ U k : Opens X)),
      (s k).toSection ⟨f x.1, hUV k ⟨x.1, x.2.2⟩⟩ =
        c i k x • (s i).toSection ⟨f x.1, hUV i ⟨x.1, x.2.1⟩⟩ ∧
      (t k).toSection ⟨x.1, x.2.2⟩ = c i k x • (t i).toSection ⟨x.1, x.2.1⟩) :
    ∃ ψ : ∀ x : X, Bundle.Pullback (f : X → Y) E x ≃L[ℂ] F x,
      ∀ i (x : U i), ψ x.1 ((s i).toSection ⟨f x.1, hUV i x⟩) = (t i).toSection x := by
  classical
  let _ : ∀ y, AddCommGroup (E y) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  let _ : ∀ x, AddCommGroup (F x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  have localEquiv (x : X) (i : ι) (hx : x ∈ U i) :
      ∃ eq : E (f x) ≃L[ℂ] F x, eq ((s i).toSection ⟨f x, hUV i ⟨x, hx⟩⟩) = (t i).toSection ⟨x, hx⟩ := by
    let bE := (s i).isLocalFrameOn.toBasisAt (hUV i ⟨x, hx⟩)
    let bF := (t i).isLocalFrameOn.toBasisAt hx
    let eE := (trivializationAt ℂ E (f x)).continuousLinearEquivAt ℂ (f x)
      (mem_baseSet_trivializationAt ℂ E (f x))
    let eF := (trivializationAt ℂ F x).continuousLinearEquivAt ℂ x
      (mem_baseSet_trivializationAt ℂ F x)
    obtain ⟨eq, heq⟩ := fiberEquivalencesFromCompatibleFrames_basisTransport bE bF eE eF
    refine ⟨eq, ?_⟩
    have hbE : bE () = (s i).toSection ⟨f x, hUV i ⟨x, hx⟩⟩ := by
      simp only [bE, IsLocalFrameOn.toBasisAt_coe, hUV i ⟨x, hx⟩, ↓reduceDIte]
    have hbF : bF () = (t i).toSection ⟨x, hx⟩ := by
      simp only [bF, IsLocalFrameOn.toBasisAt_coe, hx, ↓reduceDIte]
    rw [← hbE, ← hbF]
    change eq.toLinearEquiv (bE ()) = bF ()
    rw [heq]
    simp
  have allCharts (x : X) :
      ∃ eq : E (f x) ≃L[ℂ] F x,
        ∀ i (hx : x ∈ U i), eq ((s i).toSection ⟨f x, hUV i ⟨x, hx⟩⟩) = (t i).toSection ⟨x, hx⟩ := by
    obtain ⟨j, hj⟩ := hU.exists_mem x
    obtain ⟨eq, heq⟩ := localEquiv x j hj
    refine ⟨eq, fun i hi => ?_⟩
    let y : (U j ⊓ U i : Opens X) := ⟨x, hj, hi⟩
    obtain ⟨hE, hF⟩ := hc j i y
    change (s i).toSection ⟨f x, hUV i ⟨x, hi⟩⟩ =
      c j i y • (s j).toSection ⟨f x, hUV j ⟨x, hj⟩⟩ at hE
    change (t i).toSection ⟨x, hi⟩ = c j i y • (t j).toSection ⟨x, hj⟩ at hF
    rw [hE, map_smul, heq, ← hF]
  exact ⟨fun x => Classical.choose (allCharts x),
    fun i x => Classical.choose_spec (allCharts x.1) i x.2⟩

end HodgeAtoms
