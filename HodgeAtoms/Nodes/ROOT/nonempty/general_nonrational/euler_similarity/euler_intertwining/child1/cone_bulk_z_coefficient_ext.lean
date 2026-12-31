module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.laurent_separation

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The scalar coefficients of the native cone-bulk coefficients separate completed elements. -/
@[blueprint "cone_bulk_z_coefficient_ext"]
theorem coneBulkZCoefficient_ext
    (R : Type) [CommRing R] (r : ℤ)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R (blowupLaurent R r).1
      (blowupLaurent R r).2.2.2.1 M degM wt d) :
    let laur := blowupLaurent R r
    let A := coneBulkCompletedAlgebra data
    let coeff (x : A) (q : M) (mb : _) (j : ℕ) (t : ℤ) :=
      laur.2.2.2.2.1.2.2 j t (coneBulkCoefficient data q mb x)
    ∀ x y : A, (∀ q mb j t, coeff x q mb j t = coeff y q mb j t) → x = y := by
  intro laur A coeff
  have key : ∀ x y : ↑(degreewiseBulkCoordinateCompletion data.quotData),
      (∀ q mb j t, laur.2.2.2.2.1.2.2 j t (coneBulkCoefficient data q mb x) =
        laur.2.2.2.2.1.2.2 j t (coneBulkCoefficient data q mb y)) → x = y := by
    intro x y h
    refine sub_eq_zero.1 (coneBulkCoefficient_separation data (x - y) fun q mb =>
      blowupLaurent_separation R r _ fun j t => ?_)
    have e1 := (coneBulkCoefficient data q mb).map_sub x y
    have e2 := (laur.2.2.2.2.1.2.2 j t).map_sub (coneBulkCoefficient data q mb x)
      (coneBulkCoefficient data q mb y)
    rw [e1, e2, h q mb j t, sub_self]
  intro x y h
  with_reducible exact key x y h

end HodgeAtoms
