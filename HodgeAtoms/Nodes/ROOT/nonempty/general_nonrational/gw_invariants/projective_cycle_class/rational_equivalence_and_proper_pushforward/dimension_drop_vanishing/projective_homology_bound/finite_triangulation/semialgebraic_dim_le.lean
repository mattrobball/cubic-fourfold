module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace HodgeAtoms

/-- A subset `A` of `ℝ^M` has semialgebraic dimension at most `k` if, for every `r > k` and
every injective choice `I : Fin r → Fin M` of `r` coordinates, the image of `A` under the
coordinate projection `x ↦ (x_{I 0}, …, x_{I (r-1)})` to `ℝ^r` has empty interior. For
semialgebraic `A` this is the usual bound on the dimension (van den Dries, Tame Topology,
Chapter 4, (1.1)). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_dim_le"]
def SemialgebraicDimLE {M : ℕ} (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin M))) : Prop :=
  ∀ (r : ℕ), k < r → ∀ I : Fin r → Fin M, Function.Injective I →
    interior ((fun (x : EuclideanSpace ℝ (Fin M)) (j : Fin r) => x (I j)) '' A) = ∅

end HodgeAtoms
