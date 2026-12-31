module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra

public section

namespace HodgeAtoms.BlowupCoefficientRings

attribute [local irreducible] degreewiseBulkCoordinateCompletion

/-- Support in a fixed set of variables is closed under coefficientwise approximation. -/
@[blueprint "finite_cone_bulk_closed"]
theorem finiteConeBulkCompletion_of_coefficients
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (coords : Finset {a : ℕ // 0 < a}) (x : coneBulkCompletedAlgebra data)
    (h : ∀ β ν, ∃ y ∈ finiteConeBulkCompletion data coords,
      coneBulkCoefficient data β ν x = coneBulkCoefficient data β ν y) :
    x ∈ finiteConeBulkCompletion data coords := by
  refine (mem_finiteConeBulkCompletion data coords x).2 ?_
  intro β ν hν
  exact (h β ν).elim fun y hy =>
    hy.2.trans ((mem_finiteConeBulkCompletion data coords y).1 hy.1 β ν hν)

end HodgeAtoms.BlowupCoefficientRings
