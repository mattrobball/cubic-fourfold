module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
import TauCeti.Algebra.TensorProduct.BaseChange

public section

open TauCeti TauCeti.Hodge
open scoped TensorProduct

namespace HodgeAtoms

/-- A rational Hodge structure moves along a `ℚ`-linear isomorphism `W ≃ V`: its pieces are the
images of the old pieces under the scalar extension of the inverse isomorphism. -/
@[blueprint "rational_hodge_structure_transport"]
theorem exists_rationalHodgeStructure_transport
    {V W : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (e : W ≃ₗ[ℚ] V) (D₀ : RationalHodgeStructure V) :
    ∃ D : RationalHodgeStructure W, ∀ pq,
      D.piece pq = (D₀.piece pq).map (LinearEquiv.baseChange ℚ ℂ V W e.symm).toLinearMap := by
  let φ : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W) := LinearEquiv.baseChange ℚ ℂ V W e.symm
  let ω₀ := latticeConjugation (isBaseChange_ratTensorMap ℂ V)
  let ωW := latticeConjugation (isBaseChange_ratTensorMap ℂ W)
  have hconj : ∀ {U : Type} [AddCommGroup U] [Module ℚ U] (z : ℂ) (x : U),
      (latticeConjugation (isBaseChange_ratTensorMap ℂ U)).toEquiv
          (z ⊗ₜ[ℚ] x) = (starRingEnd ℂ z) ⊗ₜ[ℚ] x := by
    intro U _ _ z x
    have h1 : z ⊗ₜ[ℚ] x = z • ratTensorMap ℂ U x := by
      rw [ratTensorMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smulₛₗ, latticeConjugation_toEquiv_ι, ratTensorMap_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hφ : ∀ x : ℂ ⊗[ℚ] V, ωW.toEquiv (φ x) = φ (ω₀.toEquiv x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul z x =>
        calc
          ωW.toEquiv (φ (z ⊗ₜ[ℚ] x)) = ωW.toEquiv (z ⊗ₜ[ℚ] e.symm x) := by
            rw [LinearEquiv.baseChange_tmul]
          _ = (starRingEnd ℂ z) ⊗ₜ[ℚ] e.symm x := hconj z _
          _ = φ ((starRingEnd ℂ z) ⊗ₜ[ℚ] x) := by rw [LinearEquiv.baseChange_tmul]
          _ = φ (ω₀.toEquiv (z ⊗ₜ[ℚ] x)) := by rw [hconj]
  refine ⟨{ piece := fun pq => (D₀.piece pq).map φ.toLinearMap
            isInternal := ?_
            finite_support := ?_
            conj_piece := ?_ }, fun _ => rfl⟩
  · have hInternal := D₀.isInternal
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hInternal ⊢
    let o := Submodule.orderIsoMapComap φ
    refine ⟨(iSupIndep_map_orderIso_iff o).mpr hInternal.1, ?_⟩
    have h1 := o.map_iSup (fun pq => D₀.piece pq)
    rw [hInternal.2, o.map_top] at h1
    exact h1.symm
  · refine D₀.finite_support.subset ?_
    intro pq hpq hbot
    apply hpq
    rw [hbot, Submodule.map_bot]
  · intro pq
    have hmaps : ωW.toEquiv.toLinearMap.comp φ.toLinearMap =
        φ.toLinearMap.comp ω₀.toEquiv.toLinearMap := LinearMap.ext hφ
    calc
      ((D₀.piece pq).map φ.toLinearMap).map ωW.toEquiv.toLinearMap =
          (D₀.piece pq).map (ωW.toEquiv.toLinearMap.comp φ.toLinearMap) := by
        rw [← Submodule.map_comp]
      _ = (D₀.piece pq).map (φ.toLinearMap.comp ω₀.toEquiv.toLinearMap) := by rw [hmaps]
      _ = ((D₀.piece pq).map ω₀.toEquiv.toLinearMap).map φ.toLinearMap := by
        rw [Submodule.map_comp]
      _ = (D₀.piece (pq.2, pq.1)).map φ.toLinearMap := by rw [D₀.conj_piece pq]

end HodgeAtoms
