module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Hodge.BaseChange

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Hodge

namespace HodgeAtoms

/-- Pulling an indexed family of complex subspaces back through scalar extension
transports the action of degreewise conjugation to rational lattice conjugation. -/
@[blueprint "betti_direct_sum_conjugation"]
theorem bettiDirectSumConjugation
    {ι : Type*} {B V : ℕ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module ℚ (B n)]
    [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)] [∀ n, Module ℚ (V n)]
    (j : ∀ n, B n →ₗ[ℚ] V n)
    (c : ∀ n, V n →ₛₗ[starRingEnd ℂ] V n)
    (hc : ∀ n b, c n (j n b) = j n b)
    (β : (ℂ ⊗[ℚ] DirectSum ℕ B) →ₗ[ℂ] DirectSum ℕ V)
    (hβ : ∀ z b, β (z ⊗ₜ[ℚ] b) = z • DirectSum.lmap j b)
    (S : ι → Submodule ℂ (DirectSum ℕ V))
    (swap : ι → ι) (hswap : Function.Involutive swap)
    (hS : ∀ i y, y ∈ S i → DirectSum.map (fun n => (c n).toAddMonoidHom) y ∈ S (swap i))
    (i : ι) :
    ((S i).comap β).map
      (latticeConjugation (isBaseChange_ratTensorMap ℂ (DirectSum ℕ B))).toEquiv.toLinearMap =
      (S (swap i)).comap β := by
  let κ := (latticeConjugation (isBaseChange_ratTensorMap ℂ (DirectSum ℕ B))).toEquiv
  let cTotal : DirectSum ℕ V →+ DirectSum ℕ V :=
    DirectSum.map (fun n => (c n).toAddMonoidHom)
  have hκ (b : ℂ ⊗[ℚ] DirectSum ℕ B) : β (κ b) = cTotal (β b) := by
    induction b using TensorProduct.inductionOn with
    | tmul z b =>
      rw [show κ (z ⊗ₜ[ℚ] b) = (starRingEnd ℂ z) ⊗ₜ[ℚ] b by
        rw [latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul], hβ, hβ]
      ext n
      simp only [cTotal, DirectSum.map_apply, DirectSum.smul_apply, DirectSum.lmap_apply,
        LinearMap.toAddMonoidHom_coe, map_smulₛₗ, hc]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hinv (x : ℂ ⊗[ℚ] DirectSum ℕ B) : κ (κ x) = x := by
    simp only [κ, latticeConjugation_toEquiv_apply]
    exact latticeConj_involutive _ x
  change ((S i).comap β).map κ.toLinearMap = (S (swap i)).comap β
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    change β (κ b) ∈ S (swap i)
    rw [hκ]
    exact hS _ _ (Submodule.mem_comap.mp hb)
  · intro hy
    refine ⟨κ y, ?_, hinv y⟩
    change β (κ y) ∈ S i
    rw [hκ, ← hswap i]
    exact hS _ _ (Submodule.mem_comap.mp hy)

end HodgeAtoms
