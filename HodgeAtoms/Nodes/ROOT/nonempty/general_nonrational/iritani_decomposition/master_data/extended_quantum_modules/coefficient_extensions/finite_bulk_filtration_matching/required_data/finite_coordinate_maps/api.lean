module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_maps
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial
import Mathlib.Order.Preorder.Finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_maps_public.finiteCoordinateInjectionData
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_maps_public.finiteCoordinateInjectionData

public section

open scoped TensorProduct

namespace HodgeAtoms.FiniteCoordinateMapPrerequisite

/-- In the sorted tensor bases, the native injection renames the even exponents and
multiplies the target wedge by the sign of the permutation of its sorted positions.
For an increasing odd assignment the permutation is the identity. -/
theorem finiteCoordinateInjectionData_basis
    {n : ℕ} (e : Fin n → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin n → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (m : ({i : Fin n // Even (e i)} →₀ ℕ) × Finset {i : Fin n // Odd (e i)}) :
    let E := {i : Fin n // Even (e i)}
    let O := {i : Fin n // Odd (e i)}
    let E' := {a : {k : ℕ // 0 < k} // Even (d a)}
    let O' := {a : {k : ℕ // 0 < k} // Odd (d a)}
    let je : E ↪ E' :=
      ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let jo : O ↪ O' :=
      ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let sourceBasis := (MvPolynomial.basisMonomials E ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra
    let targetBasis := (MvPolynomial.basisMonomials E' ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := O')).ExteriorAlgebra
    let srcOrder := m.2.orderIsoOfFin rfl
    let tgtOrder := (m.2.map jo).orderIsoOfFin (Finset.card_map (f := jo))
    let σ : Equiv.Perm (Fin m.2.card) := srcOrder.toEquiv.trans ((m.2.equivMap jo).trans tgtOrder.toEquiv.symm)
    finiteCoordinateInjectionData e d j hj hdegree (sourceBasis m) =
      σ.sign • targetBasis (m.1.embDomain je, m.2.map jo) ∧
    (StrictMono jo → σ = Equiv.refl _) ∧
    finiteCoordinateRetractionData e d j hj hdegree
      (targetBasis (m.1.embDomain je, m.2.map jo)) =
        σ.sign⁻¹ • sourceBasis m := by
  classical
  intro E O E' O' je jo sourceBasis targetBasis srcOrder tgtOrder σ
  have hσ (i : Fin m.2.card) : (tgtOrder (σ i)).val = jo (srcOrder i).val := by
    change (tgtOrder (tgtOrder.symm (m.2.equivMap jo (srcOrder i)))).val = _
    rw [tgtOrder.apply_symm_apply] <;> rfl
  have himage : finiteCoordinateInjectionData e d j hj hdegree (sourceBasis m) =
      σ.sign • targetBasis (m.1.embDomain je, m.2.map jo) := by
    simp only [sourceBasis, targetBasis, Module.Basis.tensorProduct_apply',
      MvPolynomial.coe_basisMonomials]
    change
      Algebra.TensorProduct.map (MvPolynomial.rename je)
        (ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ jo)) _ = _
    rw [Algebra.TensorProduct.map_tmul, MvPolynomial.rename_monomial,
      ← Finsupp.embDomain_eq_mapDomain je]
    let b := Finsupp.basisSingleOne (R := ℂ) (ι := O)
    let b' := Finsupp.basisSingleOne (R := ℂ) (ι := O')
    have hwedge : ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ jo) (b.ExteriorAlgebra m.2) =
        σ.sign • b'.ExteriorAlgebra (m.2.map jo) := by
      rw [ExteriorAlgebra.basis_apply_ofCard b (rfl : m.2.card = m.2.card),
        ExteriorAlgebra.basis_apply_ofCard b' (Finset.card_map (f := jo))]
      change ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ jo)
          (ExteriorAlgebra.ιMulti ℂ m.2.card (fun i => b (srcOrder i).val)) =
        σ.sign • ExteriorAlgebra.ιMulti ℂ m.2.card (fun i => b' (tgtOrder i).val)
      rw [ExteriorAlgebra.map_apply_ιMulti, ← AlternatingMap.map_perm]
      congr 1
      funext i
      simp [b, b', hσ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hwedge, Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
      ← Int.cast_smul_eq_zsmul ℂ, TensorProduct.tmul_smul]
  refine ⟨himage, ?_, ?_⟩
  · intro hjo
    have hs : StrictMono σ := by
      intro i k hik
      apply tgtOrder.lt_iff_lt.mp
      change (tgtOrder (σ i)).val < (tgtOrder (σ k)).val
      rw [hσ, hσ]
      exact hjo (srcOrder.strictMono hik)
    exact Equiv.ext (congrFun hs.eq_id)
  · let back := finiteCoordinateRetractionData e d j hj hdegree
    have hcomp := (finiteCoordinateInjectionData_faithful e d j hj hdegree).2
    have hleft : back (finiteCoordinateInjectionData e d j hj hdegree (sourceBasis m)) =
        sourceBasis m := by
      exact DFunLike.congr_fun hcomp (sourceBasis m)
    rw [himage, map_zsmul_unit] at hleft
    have h := congrArg (fun x => σ.sign⁻¹ • x) hleft
    simpa only [smul_smul, inv_mul_cancel, one_smul] using h

end HodgeAtoms.FiniteCoordinateMapPrerequisite
