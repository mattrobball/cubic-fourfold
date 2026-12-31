module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

public section

open TopologicalSpace Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

open scoped Classical in
/-- A holomorphic line bundle on the complex manifold `Y` is a vector bundle `E → Y` with fibre `ℂ`
whose bundle charts are holomorphic (`ContMDiffVectorBundle ω`). A holomorphic local frame over an
open set `U` is a section `x ↦ s x ∈ E x` over `U` whose zero-extension satisfies Mathlib's
`IsLocalFrameOn` predicate (rank-one basis over `ℂ` and holomorphic on `U`). -/
@[ext, blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame"]
structure LocalFrame (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]
    (U : Opens Y) : Type where
  /-- The section of the line bundle on the open domain. -/
  toSection : ∀ x : U, E x
  /-- The zero-extension of the section forms a holomorphic local frame on the domain. -/
  isLocalFrameOn :
    @IsLocalFrameOn ℂ inferInstance _ inferInstance inferInstance _ inferInstance
      𝓘(ℂ, Fin d → ℂ) Y inferInstance inferInstance ℂ inferInstance inferInstance
      E inferInstance (fun _ => Module.addCommMonoidToAddCommGroup ℂ)
      inferInstance inferInstance inferInstance Unit ω
      (fun _ x => if hx : x ∈ U then toSection ⟨x, hx⟩ else 0) (U : Set Y)

end HodgeAtoms
