module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal
public import Mathlib.Data.DFinsupp.Small
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ]




/-- The index set of the monomial basis of `P`: the exponent of `λ⁻¹`, the class `d`, the exponents
of the even variables and the set of odd variables. -/
abbrev PolyIndex (Γ : Type) {J : Type} (degx : J → ℤ) : Type :=
  (ℕ × Γ) × (({j : J // Even (degx j)} →₀ ℕ) × Finset {j : J // Odd (degx j)})














end HodgeAtoms.QRR
