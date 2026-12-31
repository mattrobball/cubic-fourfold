module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.RingTheory.TensorProduct.Basic

public section

open LaurentPolynomial Ideal.extendedReesAlgebra
open scoped TensorProduct

namespace HodgeAtoms

/-- Cancellation of the image of the parameter determines the images of the
other generators of the extended Rees algebra, even after base change. -/
@[blueprint "extended_rees_parameter_rigidity"]
theorem extendedRees_parameterRigidity {R S D : Type*} [CommRing R] [CommRing S]
    [CommRing D] [Algebra R S] [Algebra S D] (I : Ideal R)
    (g h : S ⊗[R] I.extendedReesAlgebra →ₐ[S] D)
    (he : g (1 ⊗ₜ[R] tInv I) = h (1 ⊗ₜ[R] tInv I))
    (hi : Function.Injective (fun x : D => g (1 ⊗ₜ[R] tInv I) * x)) :
    g = h := by
  let : Algebra R D := Algebra.compHom D (algebraMap R S)
  let : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := (AlgHom.liftEquiv R S I.extendedReesAlgebra D).symm
  let f := e g
  let k := e h
  have ht : f (tInv I) = k (tInv I) := by
    simpa only [f, k, e, AlgHom.liftEquiv_symm_apply] using he
  have hinj : Function.Injective (fun x : D => f (tInv I) * x) := by
    simpa only [f, e, AlgHom.liftEquiv_symm_apply] using hi
  have hle : I.extendedReesAlgebra ≤
      (AlgHom.equalizer f k).map I.extendedReesAlgebra.val := by
    conv_lhs => rw [← Ideal.adjoin_eq_extendedReesAlgebra]
    apply Algebra.adjoin_le
    rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact Subalgebra.mem_map.mpr ⟨tInv I, (AlgHom.mem_equalizer _ _ _).mpr ht, coe_tInv I⟩
    · let y : I.extendedReesAlgebra :=
        ⟨C a * T 1, Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha)⟩
      have hy : tInv I * y = algebraMap R I.extendedReesAlgebra a := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, LaurentPolynomial.algebraMap_apply]
        change T (-1) * (C a * T 1) = C a
        rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
      refine Subalgebra.mem_map.mpr ⟨y, (AlgHom.mem_equalizer _ _ _).mpr ?_, rfl⟩
      apply hinj
      change f (tInv I) * f y = f (tInv I) * k y
      rw [← map_mul, hy, f.commutes, ht, ← map_mul, hy, k.commutes]
  apply e.injective
  apply AlgHom.ext
  intro a
  obtain ⟨b, hb, hab⟩ := Subalgebra.mem_map.mp (hle a.property)
  have hba : b = a := Subtype.ext hab
  exact hba ▸ (AlgHom.mem_equalizer f k b).mp hb

end HodgeAtoms
