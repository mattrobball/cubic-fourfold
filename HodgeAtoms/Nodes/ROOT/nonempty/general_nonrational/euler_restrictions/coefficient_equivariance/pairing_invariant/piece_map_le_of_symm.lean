module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- If the complexification of the inverse of a rational linear isomorphism carries each Hodge
piece of the target into the corresponding piece of the source, then the complexification of the
isomorphism carries each piece of the source into the corresponding piece of the target. -/
@[blueprint "rational_hodge_piece_map_le_of_symm"]
theorem rationalHodgePiece_map_le_of_symm
    {H H' : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    [AddCommGroup H'] [Module ℚ H'] [FiniteDimensional ℚ H']
    (e : H ≃ₗ[ℚ] H') (D : RationalHodgeStructure H) (D' : RationalHodgeStructure H')
    (h : ∀ pq, (D'.piece pq).map (LinearEquiv.baseChange ℚ ℂ H' H e.symm).toLinearMap ≤
      D.piece pq) (pq : ℤ × ℤ) :
    (D.piece pq).map (LinearEquiv.baseChange ℚ ℂ H H' e).toLinearMap ≤ D'.piece pq := by
  set A : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] H) := fun i =>
    (D'.piece i).map (LinearEquiv.baseChange ℚ ℂ H' H e.symm).toLinearMap with hA
  have htop : ⨆ i, A i = ⊤ := by
    simp only [hA]
    rw [← Submodule.map_iSup, D'.isInternal.submodule_iSup_eq_top, Submodule.map_top]
    exact LinearEquiv.range _
  have hrest : Disjoint (D.piece pq) (⨆ (i) (_ : i ≠ pq), A i) :=
    (D.isInternal.submodule_iSupIndep pq).mono_right (iSup₂_mono fun i _ => h i)
  have hle : D.piece pq ≤ A pq := by
    have h1 : (A pq ⊔ ⨆ (i) (_ : i ≠ pq), A i) ⊓ D.piece pq =
        A pq ⊔ (⨆ (i) (_ : i ≠ pq), A i) ⊓ D.piece pq := sup_inf_assoc_of_le _ (h pq)
    rw [← iSup_split_single A pq, htop, top_inf_eq, inf_comm, hrest.eq_bot, sup_bot_eq] at h1
    exact h1.le
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hle hx
  rw [LinearEquiv.baseChange_symm]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact hy

end HodgeAtoms
