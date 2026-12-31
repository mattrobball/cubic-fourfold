module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist.general_polynomial_zero_twist
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory TauCeti

namespace HodgeAtoms

/-- For `R = ℂ[x₀, …, x₅]` with its total-degree grading and `P = Proj(R)`, the
local-fraction sheaf associated to `R(0)` is isomorphic, as an `O_P`-module, to the
structure sheaf `O_P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist"]
theorem «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist» :
    Nonempty
        (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (0 : ℤ) ≅
          SheafOfModules.unit
            (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).ringCatSheaf) ∧
      SheafOfModules.IsInvertible
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (0 : ℤ)) := by
  constructor
  · exact «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist.general_polynomial_zero_twist»
      ℂ 5
  ·
    let e := Classical.choice
      («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist.general_polynomial_zero_twist»
        ℂ 5)
    let hfree : SheafOfModules.IsInvertible
        (SheafOfModules.free
          (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).ringCatSheaf)
          PUnit) := inferInstance
    exact SheafOfModules.IsInvertible.of_iso
      (e := TauCeti.SheafOfModules.freePUnitIsoUnit
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).ringCatSheaf ≪≫ e.symm)
      (h := hfree)

end HodgeAtoms

end
