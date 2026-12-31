module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

universe u v

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration.supercommutative_c_algebra"]
class SupercommutativeAlgebra {R : Type u} [CommRing R] (P : Type v) [Ring P] [Algebra R P]
    (moduleGrading : ℤ × ZMod 2 → Submodule R P) [GradedRing moduleGrading] : Type (max u v + 1)
    extends HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.SupercommutativeRing P where
  grading_eq_ringGrading : ∀ i,
    (moduleGrading i).toAddSubgroup =
      HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.SupercommutativeRing.grading (A := P) i
  algebraMap_mem_zero : ∀ c : R, algebraMap R P c ∈ moduleGrading (0, 0)



end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
