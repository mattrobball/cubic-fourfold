module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois

public section

open TauCeti
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Transitivity on algebra-valued points supplies a left inverse to the
Galois map by applying it to the universal pair over the base. -/
theorem galoisMap_injective_of_point_transitivity
    {R H A B : Type u} [CommRing R] [CommRing H] [Bialgebra R H]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra B A]
    [IsScalarTower R B A] [ComoduleAlgebra R H A]
    (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A)
    (h : ∀ (T : Type u) [CommRing T] [Algebra R T] (x y : A →ₐ[R] T),
      (∀ b : B, x (algebraMap B A b) = y (algebraMap B A b)) →
      ∃ g : H →ₐ[R] T, (Algebra.TensorProduct.lift x g (fun _ _ => Commute.all _ _)).comp
        (ComoduleAlgebra.coactAlgHom R H A) = y) :
    Function.Injective (ComoduleAlgebra.galoisMap B hB) := by
  let x := (Algebra.TensorProduct.includeLeft : A →ₐ[B] A ⊗[B] A).restrictScalars R
  let y := (Algebra.TensorProduct.includeRight : A →ₐ[B] A ⊗[B] A).restrictScalars R
  have hxy (b : B) : x (algebraMap B A b) = y (algebraMap B A b) :=
    ((Algebra.TensorProduct.includeLeft : A →ₐ[B] A ⊗[B] A).commutes b).trans
      ((Algebra.TensorProduct.includeRight : A →ₐ[B] A ⊗[B] A).commutes b).symm
  obtain ⟨g, hg⟩ := h (A ⊗[B] A) x y hxy
  let l := Algebra.TensorProduct.lift x g (fun _ _ => Commute.all _ _)
  have hright (a : A) : l (Comodule.coact (R := R) (C := H) a) = y a :=
    by simpa only [AlgHom.comp_apply, ComoduleAlgebra.coactAlgHom_apply] using DFunLike.congr_fun hg a
  have hl : Function.LeftInverse l (ComoduleAlgebra.galoisMap B hB) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [ComoduleAlgebra.galoisMap_tmul, map_mul, hright]
      have hx : l (a ⊗ₜ[R] (1 : H)) = x a := by
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rw [hx]
      change (a ⊗ₜ[B] (1 : A)) * ((1 : A) ⊗ₜ[B] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  exact hl.injective

end HodgeAtoms.Stack
