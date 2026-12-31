module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
public import TauCeti.Topology.ComplexProjectiveSpace.Inclusion
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

public noncomputable section

open CategoryTheory MonoidalCategory Bundle

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms

/-- The projective projection commutes with the successor inclusion: projecting the
zero-padded class `[v, y]` after inclusion agrees with including the projective class of
`[v, y]` into `ℂP^{n+1}`. -/
theorem finiteModelProjectiveProjection_inclusion_mk {F : Type u} [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (n : ℕ)
    (v : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) (y : F) :
    finiteModelProjectiveProjection F (n + 1)
        (finiteModelInclusion F n (n + 1) (Nat.le_succ n) (TauCeti.BalancedProduct.mk ℂˣ v y)) =
      TauCeti.ComplexProjectiveSpace.inclusion n
        (finiteModelProjectiveProjection F n (TauCeti.BalancedProduct.mk ℂˣ v y)) := by
  have hmk : ∀ (m : ℕ) (w : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ)) (z : F),
      finiteModelProjectiveProjection F m (TauCeti.BalancedProduct.mk ℂˣ w z) =
        TauCeti.ComplexProjectiveSpace.mk m
          (TauCeti.normalizeToSphere
            (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ)) × F => WithLp.toLp 2 p.1.val)
            ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℂ)).comp
              (continuous_subtype_val.comp continuous_fst))
            (fun p h => p.1.property (congrArg WithLp.ofLp h)) (w, z)) :=
    fun m w z => rfl
  rw [finiteModelInclusion_mk, hmk, hmk, TauCeti.ComplexProjectiveSpace.inclusion_mk]
  congr 1
  apply Subtype.ext
  simp only [TauCeti.coe_normalizeToSphere_apply,
    TauCeti.ComplexProjectiveSpace.coe_sphereInclusion]
  show NormedSpace.normalize (WithLp.toLp 2
      (Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1)) v.val)) =
    LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.le_succ (n + 1)))
      (NormedSpace.normalize (WithLp.toLp 2 v.val))
  have hpad : WithLp.toLp 2 (Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1)) v.val) =
      LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.le_succ (n + 1)))
        (WithLp.toLp 2 v.val) := by
    ext i
    rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply,
      Function.ExtendByZero.continuousLinearMap_apply]
    show Function.extend (Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1)) v.val 0 i = _
    by_cases hi : i.val < n + 1
    · rw [dif_pos hi]
      exact (Fin.castLE_injective (Nat.add_le_add_right (Nat.le_succ n) 1)).extend_apply
        v.val 0 (⟨i.val, hi⟩ : Fin (n + 1))
    · rw [dif_neg hi]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨j, rfl⟩
      exact hi j.isLt
  rw [hpad]
  ext i
  rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply]
  by_cases hi : i.val < n + 1
  · rw [dif_pos hi]
    simp only [NormedSpace.normalize, PiLp.smul_apply, LinearIsometry.norm_map,
      LinearIsometry.piLpExtendByZero_castLEEmb_apply, dif_pos hi]
  · rw [dif_neg hi]
    simp only [NormedSpace.normalize, PiLp.smul_apply,
      LinearIsometry.piLpExtendByZero_castLEEmb_apply, dif_neg hi, smul_zero]

end HodgeAtoms
