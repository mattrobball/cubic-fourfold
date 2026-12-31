module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.chern_add
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.algebra

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The character Chern class homomorphism preserves homogeneous degrees. -/
theorem equivariantChowCoefficientHom_homogeneous {k : Type u} [Field k] {r : ℕ}
    (p : ℕ) (F : SymmetricAlgebra ℚ
      (ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ _ p) :
    (equivariantChowCoefficientHom (k := k) (r := r) F).val ∈
      EquivariantOperationalChowClass (equivariantChowPoint (k := k) r) (p : ℤ) := by
  induction hF using Submodule.pow_induction_on_left' with
  | algebraMap q =>
    rw [Nat.cast_zero, AlgHom.commutes, Subalgebra.coe_algebraMap]
    exact equivariantOperationalChowClass_algebraMap _ q
  | add x y n _ _ ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | mem_mul m hm n x _ ihx =>
    have hm1 : (equivariantChowCoefficientHom (k := k) (r := r) m).val ∈
        EquivariantOperationalChowClass (equivariantChowPoint (k := k) r) 1 := by
      obtain ⟨v, rfl⟩ := hm
      rw [equivariantChowCoefficientHom_ι]
      induction v using TensorProduct.inductionOn with
      | tmul q χ =>
        rw [equivariantChowCharacterLinearMap_tmul, Subalgebra.coe_smul,
          equivariantChowHomogeneousOperation_coe]
        exact Submodule.smul_mem _ q (equivariantChowChernClass _ _ _).2
      | add v w hv hw =>
        rw [map_add]
        exact add_mem hv hw
    rw [map_mul, Nat.cast_succ, add_comm (n : ℤ)]
    exact equivariantOperationalChowClass_mul _ hm1 ihx

end HodgeAtoms.Stack
