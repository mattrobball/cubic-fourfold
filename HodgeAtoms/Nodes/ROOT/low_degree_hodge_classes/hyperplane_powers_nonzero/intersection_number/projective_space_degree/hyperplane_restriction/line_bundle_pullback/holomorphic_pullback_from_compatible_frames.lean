module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.pullback_class_of_bundle_equiv
public import Mathlib.Topology.Sets.OpenCover
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.fiber_equivalences_from_compatible_frames
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.holomorphicity_of_frame_preserving_equivalences
public import HodgeAtoms.Nodes.Concepts.HolomorphicUnitSheafCohomologyPullbackChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class

@[expose] public section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- Compatible local frames identify the pulled-back line bundle and both signs of its class. -/
@[blueprint "holomorphic_pullback_from_compatible_frames"]
theorem holomorphic_pullback_from_compatible_frames
    {d e : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] [SecondCountableTopology X]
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
    holomorphicUnitSheafCohomologyPullback f (-lineBundleClass e Y E) = -lineBundleClass d X F ∧
    holomorphicUnitSheafCohomologyPullback f (lineBundleClass e Y E) = lineBundleClass d X F ∧
    (∃ ψ : ∀ x : X, Bundle.Pullback (f : X → Y) E x ≃L[ℂ] F x,
      ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun p : TotalSpace ℂ (Bundle.Pullback (f : X → Y) E) =>
          TotalSpace.mk' ℂ p.1 (ψ p.1 p.2)) ∧
      ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun p : TotalSpace ℂ F => TotalSpace.mk' ℂ p.1 ((ψ p.1).symm p.2))) := by
  obtain ⟨ψ, hψ⟩ := fiber_equivalences_from_compatible_frames f E F U V hU hUV s t c hc
  have hIso := holomorphicity_of_frame_preserving_equivalences f E F U V hU hUV s t ψ hψ
  let _ (y : Y) : AddCommGroup (E y) := Module.addCommMonoidToAddCommGroup ℂ
  let _ (x : X) : AddCommGroup (F x) := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨hneg, hclass⟩ := pullback_class_of_bundle_equiv f E F ψ hIso.1
  exact ⟨hneg, hclass, ⟨ψ, hIso⟩⟩

end HodgeAtoms
