module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.euler_operator_basis_independent
import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Polynomial
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The scalar-first Euler operator is independent of the full ambient cohomology basis. -/
@[blueprint "scalar_first_euler_operator_basis_independent"]
theorem scalarFirstEulerOperator_basis_independent
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ) (hφ hunit hdeg2 hdeg)
    (L L' : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (e' : Module.Basis (Fin (L' + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
    scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e =
      scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L' e' := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  letI : SMulCommClass ℂ _ _ := Algebra.to_smulCommClass (R := ℂ) (A := type_of% a)
  rw [TensorProduct.tmul_eq_smul_one_tmul a x]
  have hκ := restrictedQuantumEulerOperator_basis_independent
    Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L L' e e'
  simp only [map_smul, scalarFirstEulerOperator_one_tmul, hκ]

end HodgeAtoms
