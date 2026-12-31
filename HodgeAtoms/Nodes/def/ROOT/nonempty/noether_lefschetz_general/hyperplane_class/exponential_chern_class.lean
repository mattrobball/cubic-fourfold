module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_exact
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [manifold : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

section LineBundle

variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- The sheaf-cohomological first Chern class `c₁ (L) = δ_Y ([L]) ∈ H² (Y, Z_Y)` of a holomorphic
line bundle `L = E` on the complex manifold `Y`: the image of its class `[L] ∈ H¹ (Y, O_Y^*)`
(`lineBundleClass`) under the connecting homomorphism `δ_Y : H¹ (Y, O_Y^*) → H² (Y, Z_Y)` of
the exponential sequence `0 → Z_Y → O_Y → O_Y^* → 0` (`exponentialSequence`, exact by
`exponentialSequence_shortExact`), in Mathlib's sheaf cohomology `Sheaf.H`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class"]
noncomputable def exponentialChernClass : Sheaf.H (exponentialSequence d Y).X₁ 2 :=
  Sheaf.H.δ (exponentialSequence_shortExact d Y) 1 2 rfl (lineBundleClass d Y E)

/-- The exponential Chern class is, by definition, the connecting homomorphism applied
to the line bundle class. -/
theorem exponentialChernClass_eq_delta :
    exponentialChernClass d Y E =
      Sheaf.H.δ (exponentialSequence_shortExact d Y) 1 2 rfl (lineBundleClass d Y E) :=
  rfl

end LineBundle

end HodgeAtoms
