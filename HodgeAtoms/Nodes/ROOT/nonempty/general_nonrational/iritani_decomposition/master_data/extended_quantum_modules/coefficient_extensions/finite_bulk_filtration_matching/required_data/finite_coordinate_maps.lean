module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

public section


/-!
Generic finite-index algebraic prerequisite for the actual `Y`-coordinate leaf.
The source/target below are the existing raw tensor products.  The generic
finite degree labels and injection do not complete the leaf's actual `Y` basis
or its parent degree identification.
-/

namespace HodgeAtoms
namespace FiniteCoordinateMapPrerequisite




/-- The forward and reverse assignments have the parent dual degree `2 - d`
and super parity `d mod 2` on both even and odd generators, separately.
The two weight conditions remain distinct components of this prerequisite. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_map_weight_preservation"]
theorem finiteCoordinateInjectionData_weight_preservation
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) :
    (∀ i : {i : Fin n // Even (e i)},
      d (j i.1) = e i.1 →
        (2 : ℤ) - (e i.1 : ℤ) = (2 : ℤ) - (d (j i.1) : ℤ)) ∧
    (∀ i : {i : Fin n // Odd (e i)},
      d (j i.1) = e i.1 →
        (2 : ℤ) - (e i.1 : ℤ) = (2 : ℤ) - (d (j i.1) : ℤ)) ∧
    (∀ i : {i : Fin n // Even (e i)},
      d (j i.1) = e i.1 → e i.1 % 2 = d (j i.1) % 2) ∧
    (∀ i : {i : Fin n // Odd (e i)},
      d (j i.1) = e i.1 → e i.1 % 2 = d (j i.1) % 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i hdeg <;> simp [hdeg]







end FiniteCoordinateMapPrerequisite
end HodgeAtoms


namespace HodgeAtoms
namespace FiniteCoordinateMapPrerequisite





end FiniteCoordinateMapPrerequisite
end HodgeAtoms
