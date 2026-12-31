module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence

public section

open CategoryTheory TopologicalSpace
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The middle term of the exponential sequence is the additive sheaf of holomorphic functions. -/
theorem exponentialSequence_X₂ (d : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] :
    (exponentialSequence d Y).X₂ =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y) := by
  rfl

end HodgeAtoms
