module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

@[expose] public section

open TopologicalSpace Bundle
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- Restriction of a holomorphic local frame to a smaller open. -/
@[blueprint "analytic_tensor_product_frames_restrict"]
def analyticTensorProductFrames_restrict
    (U V : Opens Y) (h : V ≤ U) (s : LocalFrame d Y E U) :
    LocalFrame d Y E V :=
  letI : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  LocalFrame.mk (fun x => s.toSection ⟨x.1, h x.2⟩) ((s.isLocalFrameOn.mono h).congr fun _ x (hx : x ∈ V) => by
    have hxU : x ∈ U := h hx
    simp only [hx, hxU, ↓reduceDIte])



end HodgeAtoms
