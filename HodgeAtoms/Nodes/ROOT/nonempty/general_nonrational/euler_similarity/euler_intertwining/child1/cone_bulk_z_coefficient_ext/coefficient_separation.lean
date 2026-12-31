module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- An element of a cone-bulk completion all of whose cone-bulk coefficients vanish is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation"]
theorem coneBulkCoefficient_separation
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (x : ↑(degreewiseBulkCoordinateCompletion data.quotData))
    (hx : ∀ (q : M) (mb : ({ a // Even (d a) } →₀ ℕ) × Finset { a // Odd (d a) }), coneBulkCoefficient data q mb x = 0) : x = 0 := by
  have htest : ∀ T (a : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))),
      (∀ i : M × BulkIndex[d], coneBulkCoefficientLevel wt i.1 i.2 ≤ T + 2 →
        coneTensorCoefficient (R := R) (S := S) (M := M) d i.1 i.2 a = 0) →
      a ∈ data.J T := by
    intro T a h
    exact mem_level_of_coneTensorCoefficient_eq_zero data T a
      (fun q mb hwt hb => h (q, mb)
        (coneBulkCoefficientLevel_le_of_surviving (wt := wt) (d := d) q mb T hwt hb))
  exact coneBulkCoefficient_separation_abstract data.quotData
    (I := M × BulkIndex[d]) (L := fun i => coneBulkCoefficientLevel wt i.1 i.2) (N := S)
    (g := fun i => coneBulkCoefficient data i.1 i.2 x)
    (f := fun i => coneTensorCoefficient (R := R) (S := S) (M := M) d i.1 i.2)
    (hf := fun i => coneTensorCoefficient_eq_zero_of_mem data i.1 i.2)
    (htest := htest) x
    (heq := fun i => coneBulkCoefficient_eq_levelLift data i.1 i.2 x)
    (hz := fun i => hx i.1 i.2)

end HodgeAtoms
