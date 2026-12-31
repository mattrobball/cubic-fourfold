module

public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_module_pole_coordinates
import all HodgeAtoms.Nodes.«def».iritani.fixed_divisor_module_pole_coordinates

public section

namespace HodgeAtoms

/-- The normal-coordinate polynomial and residues, written out. -/
theorem fixedDivisorModulePoleCoordinates_eq {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (exceptional : Option R)
    (p : ℕ →₀ M) (a : ℕ+ →₀ M) :
    (fixedDivisorModulePoleCoordinates exceptional p a).1 =
        Polynomial.comp
          (AddMonoidAlgebra.ofCoeff (p.mapRange (TrivSqZeroExt.inrHom R M)
            (TrivSqZeroExt.inrHom R M).map_zero) : Polynomial (TrivSqZeroExt R M))
          (exceptional.elim (-Polynomial.X)
            (fun d => Polynomial.X + Polynomial.C (TrivSqZeroExt.inl d))) ∧
      ∀ k, (fixedDivisorModulePoleCoordinates exceptional p a).2 k =
        exceptional.elim (-(TrivSqZeroExt.inr (a k))) (fun _ => TrivSqZeroExt.inr (a k)) := by
  cases exceptional with
  | none =>
    refine ⟨rfl, fun k => ?_⟩
    simp [fixedDivisorModulePoleCoordinates, TrivSqZeroExt.inrHom_apply]
  | some d =>
    refine ⟨rfl, fun k => ?_⟩
    simp [fixedDivisorModulePoleCoordinates, TrivSqZeroExt.inrHom_apply]

end HodgeAtoms
