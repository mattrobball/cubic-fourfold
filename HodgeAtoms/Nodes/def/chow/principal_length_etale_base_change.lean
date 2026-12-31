module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.OrderOfVanishing.Basic

public section

namespace HodgeAtoms.Stack

/-- A flat local extension with field closed fibre preserves the length of
the quotient by any principal ideal. -/
@[blueprint "chow_principal_length_etale_base_change"]
theorem principalLength_baseChange {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B]
    (hf : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B)
    (a : A) : Ring.ord B (algebraMap A B a) = Ring.ord A a := by
  have h := IsLocalRing.length_baseChange A B (A ⧸ Ideal.span {a})
  have hclosed : Module.length B (B ⧸ IsLocalRing.maximalIdeal B) = 1 := by
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal B, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  rw [hf, hclosed, mul_one] at h
  rw [Ring.ord, Ring.ord, ← h]
  have hquot :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (Ideal.span {a})).toLinearEquiv.length_eq
  change Module.length B (B ⧸ Ideal.map (algebraMap A B) (Ideal.span {a})) = _ at hquot
  rw [Ideal.map_span, Set.image_singleton] at hquot
  exact hquot

end HodgeAtoms.Stack
