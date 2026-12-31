module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_chow
public import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Scalar extension of the integral product basis, with prescribed vectors. -/
theorem productProj_rational_basis (K : Type u) [Field K] (n r : ℕ) (d : ℤ) :
    let I := {α : Fin r → Fin (n + 1) //
      ((r * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = d}
    ∃ B : Module.Basis I ℚ (ℚ ⊗[ℤ] Stacks.Chow.chowGroup
        (Stacks.Chow.fieldChowSituation K) (sX_r K n r) d),
      ∀ α : I, B α = (1 : ℚ) ⊗ₜ[ℤ]
        Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r) α.2
          (monomialCap K n r (fun j => (α.1 j).val)
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
              ((r * n : ℕ) : ℤ))) := by
  intro I
  let v := fun α : I =>
    Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r) α.2
      (monomialCap K n r (fun j => (α.1 j).val)
        (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
          ((r * n : ℕ) : ℤ)))
  let e := LinearEquiv.ofBijective (Finsupp.linearCombination ℤ v)
    (productProj_chowBasis_bijective K n r d)
  refine ⟨(Module.Basis.ofRepr e.symm).baseChange ℚ, ?_⟩
  intro α
  rw [Module.Basis.baseChange_apply, Module.Basis.coe_ofRepr]
  change (1 : ℚ) ⊗ₜ[ℤ] (Finsupp.linearCombination ℤ v (Finsupp.single α 1)) =
    (1 : ℚ) ⊗ₜ[ℤ] v α
  rw [Finsupp.linearCombination_single, one_smul]

end HodgeAtoms.Stack
