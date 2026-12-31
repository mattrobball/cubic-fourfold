module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [manifold : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

/-- The exponential sequence is exact: `Z_Y → O_Y` is injective with image the kernel of
`f ↦ exp (2πi f)` (the locally constant integer-valued functions, since `exp (2πi z) = 1` exactly
for `z ∈ ℤ` and holomorphic functions are continuous), and `f ↦ exp (2πi f)` is surjective onto
`O_Y^*` as a map of sheaves, since a nowhere-zero holomorphic function has a holomorphic logarithm
near each point (a branch of `log` on a disc around the value). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_exact"]
theorem exponentialSequence_shortExact : (exponentialSequence d Y).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?exact ?mono ?epi
  · -- image of Z_Y → O_Y equals the kernel of f ↦ exp(2πi f), checked on stalks
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.ab_exact_iff]
    intro s hs
    exact exponentialSequence_stalk_exact d Y x s hs
  · -- Z_Y → O_Y is a monomorphism, checked on stalks
    rw [TopCat.Presheaf.mono_iff_stalk_mono]
    intro x
    rw [AddCommGrpCat.mono_iff_injective]
    exact exponentialSequence_stalkMap_f_injective d Y x
  · -- O_Y → O_Y^* is an epimorphism: surjective on stalks (local holomorphic logarithm)
    refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp ?_
    refine (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).2 ?_
    intro x
    exact exponentialSequence_stalkMap_g_surjective d Y x


end HodgeAtoms
