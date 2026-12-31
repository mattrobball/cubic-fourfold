module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import TauCeti.LinearAlgebra.Determinant.ConstantRank
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

public section
open Module TensorProduct exteriorPower

/-- A finite projective module of constant rank `a` has zero `(a+1)`st exterior power. -/
@[blueprint "ses_det_lift_ext_power_vanish"]
theorem HodgeAtoms.sesDetLiftExtPowerVanish
    {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [Module.Finite R U] [Module.Projective R U]
    {a : ℕ} (ha : ∀ p, Module.rankAtStalk (R := R) U p = a)
    (x : Fin (a+1) → U) :
    ιMulti R (a+1) x = 0 := by
  apply Module.eq_zero_of_localization_maximal
    (fun P (_ : P.IsMaximal) =>
      Localization.AtPrime P ⊗[R] (⋀[R]^(a+1) U))
    (fun P (_ : P.IsMaximal) =>
      TensorProduct.mk R (Localization.AtPrime P) (⋀[R]^(a+1) U) (1 : Localization.AtPrime P))
  intro P hP
  let A := Localization.AtPrime P
  let e := (exteriorPower.baseChangeEquiv R U A (a+1)).symm
  have : Module.Free A (A ⊗[R] U) := Module.free_of_flat_of_isLocalRing
  have hfin : Module.finrank A (A ⊗[R] U) = a := by
    rw [← rankAtStalk_eq_finrank_tensorProduct (M := U) ⟨P, inferInstance⟩, ha]
  have hm : e.symm ((TensorProduct.mk R A (⋀[R]^(a+1) U) (1 : A))
      (ιMulti R (a+1) x)) = 0 :=
    exteriorPower.eq_zero_of_finrank_lt (a+1) (by rw [hfin]; omega) _
  have hm' : e.symm ((TensorProduct.mk R A (⋀[R]^(a+1) U) (1 : A))
      (ιMulti R (a+1) x)) = e.symm 0 := by simpa using hm
  exact e.symm.injective hm'
