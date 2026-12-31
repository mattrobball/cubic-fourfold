module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization

@[expose] public section

open TopologicalSpace Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
  {E : Y → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- A holomorphic local frame is nowhere zero on its open domain `U`. -/
theorem LocalFrame.ne_zero {U : Opens Y} (s : LocalFrame d Y E U) (x : U) : s.toSection x ≠ 0 := by
  let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  have hli := s.isLocalFrameOn.linearIndependent x.2
  have hne := linearIndependent_unique_iff.mp hli
  simpa [x.2] using hne

/-- A holomorphic local frame is holomorphic as a map from `U` to the total space `TotalSpace ℂ E`. -/
theorem LocalFrame.contMDiff {U : Opens Y} (s : LocalFrame d Y E U) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, ℂ)) ω
      (fun x : U => (⟨x, s.toSection x⟩ : TotalSpace ℂ E)) := by
  classical
  let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  have h : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, ℂ)) ω
      (fun x : Y => (⟨x, if hx : x ∈ U then s.toSection ⟨x, hx⟩ else 0⟩ : TotalSpace ℂ E)) (U : Set Y) :=
    s.isLocalFrameOn.contMDiffOn ()
  exact (h.comp_contMDiff contMDiff_subtypeVal fun x => x.2).congr fun x => by
    simp [x.2]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)] in
open scoped Classical in
/-- A nowhere-zero holomorphic section of a holomorphic line bundle over an open set `U` defines
a Mathlib `IsLocalFrameOn` over `U` via its zero-extension. -/
theorem LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff {U : Opens Y}
    (s : ∀ x : U, E x) (hne : ∀ x, s x ≠ 0)
    (hdiff : ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, ℂ)) ω
      (fun x : U => (⟨x, s x⟩ : TotalSpace ℂ E))) :
    letI : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
    IsLocalFrameOn 𝓘(ℂ, Fin d → ℂ) ℂ ω
      (fun (_ : Unit) (x : Y) => if hx : x ∈ U then s ⟨x, hx⟩ else 0) (U : Set Y) := by
  let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  let σ (x : Y) : E x := if hx : x ∈ U then s ⟨x, hx⟩ else 0
  apply IsLocalFrameOn.of_finrank_eq_one (by simp : Module.finrank ℂ ℂ = 1)
    (σ := σ)
  · intro x hx
    have hx' : x ∈ U := hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    change ContMDiffAt 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, ℂ)) ω
      (fun y : Y => (⟨y, σ y⟩ : TotalSpace ℂ E)) (⟨x, hx'⟩ : U).1
    rw [← contMDiffAt_subtype_iff]
    exact (hdiff ⟨x, hx'⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp [σ, z.2])
  · intro x hx
    have hx' : x ∈ U := hx
    simpa only [σ, hx', ↓reduceDIte] using hne ⟨x, hx'⟩

end HodgeAtoms
